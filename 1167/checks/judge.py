"""Second-pass evidence reconciliation. Reject omissions and empty or reused reports."""
from pathlib import Path
import csv, json, re, sys
from protocol import BASE, PRINCIPAL, CLOSED, CERT, ALLOWED, require, roots, exact_names, output, sha, run
import checked_names,axiom_lists

def evidence(report,stamp,required):
    require(report.get('session')==stamp,'stale report')
    require(report.get('exit')==0,'failed stage '+report.get('name',''))
    require(report.get('length',0)>0,'empty verifier output')
    require(report.get('name') in required,'unknown stage')

def reports(folder,names,stamp):
    for stage in names:
        j=folder/(stage+'.json')
        require(j.is_file(),'missing stage '+stage)
        r=json.loads(j.read_text())
        evidence(r,stamp,names)
        f=folder/(stage+'.log')
        require(r['name']==stage and f.is_file() and sha(f)==r['sha256'] and f.stat().st_size==r['length'],
                'altered log '+stage)

def inspect_signatures(s):
    rt=roots()
    printed=axiom_lists.lists(s)
    exact_names([n for n,_ in printed],rt,'signatures')
    for n,a in printed: require(a<=ALLOWED,'unexpected postulate '+n)
    for n in CLOSED:
        require(s.count(n+' :')>=2,'missing explicit type '+n)

def inspect_driver(report,inventory):
    s=report.read_text()
    require(s.rstrip().endswith('== result: passed') and 'PANIC' not in s,'driver did not finish cleanly')
    require(s.count('REJECTED '+PRINCIPAL[0]+' declTypeMismatch')==1 and
            s.count('REJECTED '+CERT+'weaken_consistency appTypeMismatch')==1,'wrong kernel controls')
    checked_names.check(report,inventory)
    return set(inventory.read_text().splitlines())

def export_controls(s):
    """There are two runs, not necessarily two panics. A dependent of a changed
    type can reach the same equality check in the other worker."""
    ids=re.findall(r'^== rejection control (\S+)$',s,re.M)
    require(ids==['wrongtype','wrongarg'],'missing or repeated nanoda control runs')
    require('panicked' not in s.split('== rejection control')[0],'panic during valid export')
    workers=json.loads((BASE/'checker/nanoda-main.json').read_text())['num_threads']
    found={}
    for key in ids:
        block=s.split('== rejection control '+key+'\n',1)[1].split('== ',1)[0].strip().splitlines()
        require(bool(block) and block[-1]=='exit 101','abnormal exit for '+key)
        ats=[]; count=0
        for line in block[:-1]:
            if not line or line.startswith('note: run with '): continue
            if line=='assertion failed: self.def_eq(u, v)':
                count+=1
                continue
            match=re.fullmatch(r"thread 'thread_(\d+)' (?:\(\d+\) )?panicked at src/tc\.rs:1006:\d+:",line)
            require(bool(match),'unexpected nanoda diagnostic '+key+' '+line[:160])
            ats.append(int(match[1]))
        require(0<count==len(ats)==len(set(ats))<=workers and max(ats)<workers,
                'incomplete nanoda diagnostic '+key)
        found[key]=count
    return found

def check_graph_roots(path):
    """The graph reports 245 theorems plus four formula diagnostics.
    Spell the latter out independently of the graph writer."""
    with path.open(encoding='utf-8',newline='') as f:
        names=[r['root'] for r in csv.DictReader(f,delimiter='\t')]
    exact_names(names,[*roots(),CERT+'Finite.Degree',CERT+'Local.Hyp',CERT+'SC','Erdos1167.FO.Q'],
                'graph roots')

def reconcile(folder):
    g=folder/'graph'
    stats=json.loads((g/'summary.json').read_text())
    rt=roots()
    with (g/'nodes.tsv').open() as f:
        graph={r['name']:r['kind'] for r in csv.DictReader(f,delimiter='\t')}
    require(len(graph)==stats['nodes'] and stats['roots']==len(rt),'graph coverage mismatch')
    check_graph_roots(g/'roots.tsv')
    inspect_signatures((folder/'signatures.log').read_text())
    deps=(folder/'dependencies.log').read_text()
    totals=list(map(int,re.findall(r'^constants (\d+): definitions ',deps,re.M)))
    require(len(totals)==2 and totals[0]==len(graph),'compiled closure differs from dependency audit')
    require('exceptions to (F0), (F1), (F2), (F3): 0 []' in deps,'constructor checks')
    require('Lean.reduceBool or Lean.reduceNat: false' in deps,'native reduction')
    for what in ('audit','dependencies'):
        require('result: nothing was rejected' in (folder/(what+'.log')).read_text(),what+' did not pass')
    original=inspect_driver(folder/'lean4lean-original.log',folder/'lean4lean-original.names')
    strict=inspect_driver(folder/'lean4lean-strict.log',folder/'lean4lean-strict.names')
    exact_names(strict,original,'driver variants')
    require(len(original)==totals[1] and original<=set(graph),'annotation-erased closure mismatch')
    (g/'erased-only-difference.txt').write_text(''.join(n+'\n' for n in sorted(set(graph)-original)))
    meta=json.loads((folder/'nanoda-export.json').read_text())
    inv=folder/'nanoda.names'
    require(sha(inv)==meta['inventory_sha256'],'export inventory digest')
    ns=[line.split('\t') for line in inv.read_text().splitlines()]
    exact_names([n for n,k in ns],graph,'nanoda vs unmodified closure')
    for n,k in ns: require(graph[n]==('postulate' if k=='axiom' else k),'declaration kind mismatch '+n)
    s=(folder/'nanoda.log').read_text()
    counts=re.findall(r'^Checked (\d+) declarations with no errors$',s,re.M)
    require(counts==[str(len(ns))] and meta['count']==len(ns) and meta['roots']==len(rt),'empty or incomplete nanoda')
    require('export with sha256 '+meta['export_sha256'] in s,'wrong export hash')
    require(meta['argument_control']['affected']==[CERT+'weaken_consistency'] and meta['type_control']['target']==PRINCIPAL[0],
            'wrong mutation target')
    failures=export_controls(s)
    require(s.rstrip().endswith('== result: passed'),'missing nanoda result')
    for n in PRINCIPAL: require('theorem '+n+' ' in s,'nanoda did not print '+n)
    checks={}
    for name in ('lean4lean-original','lean4lean-strict','nanoda'):
        s=(folder/(name+'.log')).read_text()
        bins=re.findall(r'^(binary|exporter|configuration) sha256 ([a-f0-9]{64})$',s,re.M)
        require(len(bins)==(3 if name=='nanoda' else 1),'missing executable provenance '+name)
        checks[name]={'executables':dict(bins),'report':sha(folder/(name+'.log')),'inventory':sha(folder/(name+'.names'))}
        if name!='nanoda':
            checks[name]['operations']=int(re.search(r'^checked (\d+) declarations',s,re.M)[1])
    require(checks['lean4lean-original']['executables']!=checks['lean4lean-strict']['executables'],'identical driver executables')
    output({'roots':len(rt),'root_names':rt,'checks':checks,'export':meta,
            'workers_rejecting':failures,'compiled':len(graph),'after_erasure':len(original),'nodes_sha256':sha(g/'nodes.tsv'),
            'modules_sha256':sha(g/'modules.tsv'),'edges_sha256':sha(g/'edges.tsv.gz')},folder/'coverage.json')
    print('RECONCILED',len(rt),'roots,',len(graph),'raw declarations,',len(original),'after parameter erasure')
if __name__=='__main__': run(lambda:reconcile(Path(sys.argv[1])))
