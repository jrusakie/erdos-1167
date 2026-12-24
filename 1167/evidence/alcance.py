#!/usr/bin/env python3
"""Read the released graph without Lean or the checker drivers. Python >= 3.10."""
from array import array
from collections import Counter, defaultdict, deque
from pathlib import Path
import argparse, csv, gzip, json, sys

BASE = Path(__file__).resolve().parents[1]
CERT = 'Erdos1167.Certificate.'
MAIN = [CERT+n for n in ('independence_of_zfc', 'joint_relative_consistency',
        'positive_relative_consistency', 'negative_relative_consistency', 'positive_nonrefutability')]
EXTENDED = MAIN + [CERT+n for n in ('Finite.independence','Finite.joint','Finite.negative',
        'Finite.no_gch','Finite.retained','Finite.not_forced','Local.negative','Local.joint','Local.independence')]
AX = ('Classical.choice', 'Quot.sound', 'propext')

def require(c, message):
    if not c:
        raise ValueError(message)

def read(folder, file):
    with (folder / file).open(encoding='utf-8', newline='') as h:
        return list(csv.DictReader(h, delimiter='\t'))

def walk(graph, source):
    prev = {source: -1}
    fringe = deque([source])
    while fringe:
        u = fringe.popleft()
        for v in graph[u]:
            if v not in prev:
                prev[v] = u
                fringe.append(v)
    return prev

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph', type=Path, default=BASE / 'logs' / 'graph')
    parser.add_argument('--root', help='Fully qualified name, including namespace')
    parser.add_argument('--to', help='Print one shortest path from the given node')
    parser.add_argument('--paths', help='Write paths from each of the 14 closed implications to every axiom',
                        type=Path)
    parser.add_argument('--matrix', help='Write a dependency matrix of all listed statements against the 14 implications', type=Path)
    opt = parser.parse_args()
    require(bool(opt.root)==bool(opt.to),'use --root and --to together')
    g = opt.graph
    rows = read(g, 'nodes.tsv')
    mods = read(g, 'modules.tsv')
    summaries = read(g, 'roots.tsv')
    idx = {r['name']:i for i,r in enumerate(rows)}
    provider = {r['module']:r['provider'] for r in mods}
    require(len(idx)==len(rows) and all(int(r['id'])==i for i,r in enumerate(rows)), 'node ids')
    require(len(mods)==len(provider),'module names')
    used = Counter(r['module'] for r in rows)
    require(set(used)<=set(provider) and all(used[r['module']]==int(r['declarations']) for r in mods),
            'module counts')
    graph = [array('I') for _ in rows]
    roles = Counter()
    last = -1
    seen = set()
    with gzip.open(g / 'edges.tsv.gz','rt',encoding='utf-8') as h:
        require(next(h).strip()=='from\trole\tto','edge header')
        for line in h:
            a,r,b = line.rstrip().split('\t')
            u,v = int(a),int(b)
            require(last<=u and 0<=u<len(rows) and 0<=v<len(rows),'edges or order')
            if u!=last:
                seen.clear()
                last=u
            require((r,v) not in seen,'duplicate labeled edge')
            seen.add((r,v))
            graph[u].append(v)
            roles[r]+=1
    def path(prev, v):
        route = []
        while v!=-1:
            route.append(rows[v]['name'])
            v=prev[v]
        return route[::-1]
    if opt.root:
        prev = walk(graph,idx[opt.root])
        end = idx[opt.to]
        if end not in prev:
            print('UNREACHABLE', opt.root, opt.to)
            sys.exit(2)
        print('\n'.join(path(prev,end)))
        return
    require(sorted(r['name'] for r in rows if r['kind']=='postulate')==list(AX),'axiom set')
    require([r['root'] for r in summaries[:5]]==MAIN,'root order')
    importers = Counter(r['provider'] for r in mods)
    print('nodes',len(rows),'distinct labeled edges',sum(roles.values()),'modules',len(mods))
    print('roles',json.dumps(roles,sort_keys=True))
    print('modules by provider',json.dumps(importers,sort_keys=True))
    paths = {}
    totals = [0]*len(rows)
    by_root={s['root']:s for s in summaries}
    require(len(by_root)==len(summaries) and all(n in by_root for n in EXTENDED), 'roots missing')
    for j,key in enumerate(EXTENDED):
        prev = walk(graph,idx[key])
        counts = Counter(rows[i]['kind'] for i in prev)
        detected = sorted(rows[i]['name'] for i in prev if rows[i]['kind']=='postulate')
        s=by_root[key]
        require([len(prev),counts['thm'],counts['ind'],counts['opaque']]==
            [int(s[c]) for c in ('declarations','theorems','inductives','opaques')],key+' counts')
        require(detected==list(AX)==s['postulates'].split(','),key+' axioms')
        paths[key] = {n:path(prev,idx[n]) for n in AX}
        for v in prev:
            totals[v] += 2**j
        print(key, len(prev),json.dumps(Counter(provider[rows[v]['module']] for v in prev),sort_keys=True))
    require([b&31 for b in totals]==[int(r['roots_bitmask']) for r in rows], 'mask differs from reachable roots')
    print('five root masks', sorted(Counter(b&31 for b in totals).items()))
    if opt.matrix:
        with opt.matrix.open('x',encoding='utf-8',newline='') as h:
            writer=csv.writer(h,delimiter='\t',lineterminator='\n')
            writer.writerow(['declaration']+EXTENDED)
            for s in summaries:
                b=totals[idx[s['root']]]
                writer.writerow([s['root']]+[(b >> j)&1 for j in range(len(EXTENDED))])
    print('provider\tpositive only\tnegative only\tshared\toutside both\tall roots')
    for tag in sorted(importers):
        z=Counter((x&12) for x,r in zip(totals,rows) if provider[r['module']]==tag)
        print(tag,z[4],z[8],z[12],z[0],sum(z.values()),sep='\t')
    if opt.paths:
        with opt.paths.open('x',encoding='utf-8') as h:
            json.dump(paths,h,indent=2,ensure_ascii=False)
            h.write('\n')
    print('finite and original negative, original positive')
    for i,j in [(7,3),(7,2),(11,7),(7,9),(3,2)]:
        cnt=Counter(((b>>i)&1, (b>>j)&1) for b in totals)
        print(EXTENDED[i],EXTENDED[j],'only first',cnt[1,0],'both',cnt[1,1],'only second',cnt[0,1])
    print('OK 14 roots, modules, five-root bitmasks, 42 paths to axioms')

if __name__=='__main__':
    main()

