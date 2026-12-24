#!/usr/bin/env python3
"""Compare the two recorded local runs. Reads only, using the Python standard library.
Default layout: 1167/ and reproduccion/ under the same directory.
A successful comparison does not compile or certify a proof.
"""
import argparse, csv, gzip, hashlib, json, re
from pathlib import Path
PROGRAM='4461620d79bfc90090b451cfedb45fe6fd33d13ee790eb2ab6d5784e09d92e19'
NAMES='aa554a914b99301b60072b9ab4b383b18f83adb7a7b44af8d74c57a697cd17c1'
STAGES=('root-lock statement scan-controls scan axiom-controls external packages build '
        'external-after packages-after signatures sharp attacks check controls audit dependencies fresh '
        'graph-check module-map run-lean4lean run-nanoda agreement mutants leanchecker bridge-packages '
        'pinned-comparison bridge bridge-after').split()
DRIVERS=['lean4lean-original','lean4lean-strict','nanoda']
COUNTS=dict(accepted=38,rejected_as_planned=118,semantic_proofs=12,
            omitted=0,inconclusive=0,harness_errors=0)
def ensure(p,why):
    if not p: raise ValueError(why)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def data(p):
    return json.loads(p.read_bytes())
def rows(p):
    with p.open(encoding='utf-8',newline='') as h:
        return list(csv.DictReader(h,delimiter='\t'))
def relative(root,item):
    p=root/item
    ensure(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root.resolve()),
           'unsafe or missing file '+item)
    return p
def verify_sums(root,manifest,n):
    seen=set()
    for line in manifest.read_text(encoding='utf-8').splitlines():
        h,s=line.split('  ',1)
        ensure(s not in seen and digest(relative(root,s))==h,'duplicate or mismatched '+s)
        seen.add(s)
    ensure(len(seen)==n,'unexpected number of entries '+manifest.name)
    return seen
def one(folder,manifest,roots):
    accept=data(folder/'acceptance.json')
    run=data(folder/'run.json')
    index=data(folder/'reports.json')
    cov=data(folder/'coverage.json')
    ensure(accept['status']=='ACCEPTED' and run['mode']=='clean'
        and run['result']=='CLEAN CHECKS COMPLETE','partial or failed check')
    ensure(accept['programs_sha256']==PROGRAM and run['roots_sha256']==NAMES,'different program or roots')
    ensure(accept['manifest_sha256']==digest(manifest),'wrong manifest')
    ensure(accept['reports_sha256']==digest(folder/'reports.json')
           and accept['coverage_sha256']==digest(folder/'coverage.json'),'report digest')
    ensure(len(index)==84 and set(index)|{'reports.json','acceptance.json'}==
           {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()},'missing or extra record')
    for s,h in index.items():
        ensure(digest(relative(folder,s))==h,'stale report '+s)
    ensure(accept['session']==run['session'] and run['start']==accept['started']
        and run['updated']==accept['finished'] and run['environment']==accept['toolchain'],'run identity')
    ensure(run['stages']==STAGES,'missing or reordered stages')
    stages={}
    for s in STAGES:
        meta=data(folder/(s+'.json'))
        log=folder/(s+'.log')
        ensure(meta['name']==s and meta['exit']==0 and meta['session']==run['session'],'stage failed '+s)
        ensure(meta['sha256']==digest(log) and meta['length']==log.stat().st_size>0,'stage output '+s)
        stages[s]=meta
    ensure(cov['root_names']==accept['roots']==roots and cov['roots']==len(set(roots))==len(roots)==245,
           'different declarations')
    ensure((cov['compiled'],cov['after_erasure'])==(29041,28946),'unexpected declaration count')
    stats=data(folder/'graph/summary.json')
    ensure((stats['roots'],stats['nodes'],stats['raw_references'],stats['distinct_edges'])==
           (245,29041,914208,893432),'graph dimensions')
    ensure(set(stats['axioms'])=={'propext','Quot.sound','Classical.choice'},'unexpected axioms')
    for k,f in [('modules','modules.tsv'),('nodes','nodes.tsv'),('edges','edges.tsv.gz')]:
        ensure(cov[k+'_sha256']==digest(folder/'graph'/f),'graph link '+k)
    gr=rows(folder/'graph/roots.tsv')
    diag=['Erdos1167.Certificate.'+s for s in ['Finite.Degree','Local.Hyp','SC']]+['Erdos1167.FO.Q']
    ensure([x['root'] for x in gr]==roots+diag,'graph root order')
    decls={r['name']:r['kind'] for r in rows(folder/'graph/nodes.tsv')}
    ensure(len(decls)==cov['compiled'] and set(roots)<=set(decls),'unchecked root')
    ensure(set(cov['checks'])==set(DRIVERS),'checker set')
    inventories={}
    for worker in DRIVERS:
        names=folder/(worker+'.names')
        log=folder/(worker+'.log')
        meta=cov['checks'][worker]
        ensure(digest(names)==meta['inventory'] and digest(log)==meta['report'],'inventory or report '+worker)
        body=log.read_text(encoding='utf-8')
        bins=dict(re.findall(r'^(binary|exporter|configuration) sha256 ([a-f0-9]{64})$',body,re.M))
        ensure(bins==meta['executables'] and 'binary' in bins and body.rstrip().endswith('== result: passed'),
               'binary or conclusion '+worker)
        if worker=='nanoda':
            records=[r.split('\t') for r in names.read_text(encoding='utf-8').splitlines()]
            ensure(len(records)==len(decls) and
                   {n:'postulate' if k=='axiom' else k for n,k in records}==decls,'nanoda names and kinds')
            exp=cov['export']
            ensure(data(folder/'nanoda-export.json')==exp and exp['inventory_sha256']==digest(names)
                and exp['count']==len(decls) and exp['roots']==len(roots)
                and 'export with sha256 '+exp['export_sha256'] in body
                and 'Checked 29041 declarations with no errors' in body,'export')
            ensure(set(cov['workers_rejecting'])=={'wrongarg','wrongtype'} and
                   min(cov['workers_rejecting'].values())>=1,'negative control')
        else:
            lines=names.read_text(encoding='utf-8').splitlines()
            inv=set(lines)
            ensure(len(inv)==len(lines)==cov['after_erasure'] and set(roots)<=inv<=set(decls)
                   and meta['operations']==27470,'Lean4Lean coverage '+worker)
            inventories[worker]=inv
    ensure(inventories[DRIVERS[0]]==inventories[DRIVERS[1]],'Lean4Lean disagreement')
    ensure(set(decls)-inventories[DRIVERS[0]]==set((folder/'graph/erased-only-difference.txt').read_text().splitlines()),
           'erased difference')
    replay=re.findall(r'^replaying (\S+)$',(folder/'leanchecker.log').read_text(),re.M)
    ensure(len(replay)==len(set(replay))==952,'replayed modules')
    m=folder/'mutations'
    tests=rows(m/'MUTACIONES.tsv')
    ensure(data(m/'counts.json')==COUNTS,'negative suite')
    ensure(len(tests)==len({t['key'] for t in tests})==168 and all(t['actual']==t['expected'] for t in tests),
           'mutation outcomes')
    for tag,n in [('valid',0),('changed',1)]:
        meta=data(m/(tag+'.json'))
        ensure(meta['status']==n and digest(m/(tag+'.txt'))==meta['source_sha256']
            and digest(m/(tag+'.jsonl'))==meta['log_sha256'],'positive or negative consumer '+tag)
    return dict(accept=accept,run=run,index=index,coverage=cov,stages=stages,replay=sorted(replay),tests=tests)


def contrast(base,new_dir):
    base=base.resolve()
    old_dir=base/'logs'
    new_dir=new_dir.resolve()
    ensure(old_dir!=new_dir,'same directory twice')
    inputs=verify_sums(base,base/'SHA256SUMS',706)
    ensure(digest(base/'CODE.sha256')==PROGRAM and digest(base/'checker/roots.txt')==NAMES,'pinned digests')
    programs=verify_sums(base,base/'CODE.sha256',501)
    core=base/'evidence/core/INPUT.sha256'
    ensure(verify_sums(base,core,504)==programs|{'CODE.sha256','NOTICE','LICENSE'}<=inputs,'core input set')
    roots=(base/'checker/roots.txt').read_text(encoding='utf-8').splitlines()
    a=one(old_dir,core,roots)
    b=one(new_dir,base/'SHA256SUMS',roots)
    x,y=a['accept'],b['accept']
    ensure(x['session']!=y['session'] and x['finished']<=y['started'],'same or overlapping run')
    for key in ['cache','toolchain','programs_sha256','roots']:
        ensure(x[key]==y[key],'changed '+key)
    ensure(a['replay']==b['replay'],'module list')
    ensure(set(a['index'])==set(b['index']),'report inventory')
    differences=sorted(s for s in a['index'] if a['index'][s]!=b['index'][s])
    for key in ['signatures.log','check.log','sharp.log','attacks.log','controls.log','dependencies.log',
                'graph/summary.json','graph/nodes.tsv','graph/roots.tsv','graph/paths.json',
                'graph/erased-only-difference.txt','nanoda.names','nanoda-export.json',
                'pinned-comparison.log','mutations/plan.tsv','mutations/counts.json',
                'mutations/valid.txt','mutations/changed.txt']:
        ensure(key in a['index'] and key not in differences,'unexpected discrepancy '+key)
    def bridge(folder):
        # The Lake job counter is retained. Elapsed time in the build message is volatile.
        return re.sub(r'(?m)^([⚠✔] \[\d+/\d+\] Built Bridge) \([\d.]+m?s\)$',r'\1',
                      (folder/'bridge.log').read_text(encoding='utf-8'))
    ensure(bridge(old_dir)==bridge(new_dir),'bridge changed beyond Lake timing')
    ensure(gzip.decompress((old_dir/'graph/edges.tsv.gz').read_bytes())==
           gzip.decompress((new_dir/'graph/edges.tsv.gz').read_bytes()),'changed dependency edge')
    for key,expected in [('MUTACIONES.tsv','mutations/MUTACIONES.tsv'),('checks/PLAN.tsv','mutations/plan.tsv')]:
        ensure(digest(base/key)==digest(old_dir/expected),'detached table '+key)
    ensure(a['tests']==b['tests'],'adversarial cases differ')
    ensure(a['coverage']['export']==b['coverage']['export'],'export identity')
    m1=rows(old_dir/'graph/modules.tsv')
    m2=rows(new_dir/'graph/modules.tsv')
    ensure(len(m1)==len(m2)==1476,'module inventory')
    for k in ('module','source','declarations','provider','source_sha256'):
        ensure([r[k] for r in m1]==[r[k] for r in m2],'changed module '+k)
    col_diff={k:sum(l[k]!=r[k] for l,r in zip(m1,m2)) for k in ('olean_sha256','server_sha256','private_sha256')}
    changed_bins={}
    for t in DRIVERS:
        c1=a['coverage']['checks'][t]
        c2=b['coverage']['checks'][t]
        ensure(c1['inventory']==c2['inventory'],'different checked names '+t)
        ensure(set(c1['executables'])==set(c2['executables']),'missing executable '+t)
        for k,v in c1['executables'].items():
            if v!=c2['executables'][k]: changed_bins[t+'.'+k]=[v,c2['executables'][k]]
    stages=[]
    for s in STAGES:
        st,nd=a['stages'][s],b['stages'][s]
        ensure(st['command']==nd['command'] and st['cwd']==nd['cwd'],'stage command '+s)
        stages.append(dict(stage=s,exits=[st['exit'],nd['exit']],seconds=[st['elapsed'],nd['elapsed']],
                           identical_output=st['sha256']==nd['sha256']))
    def summary(w):
        ret={k:w['accept'][k] for k in ('session','manifest_sha256','reports_sha256','started','finished')}
        ret.update(seconds=w['run']['elapsed'],
                   maxrss_children=max(p['maxrss_children_so_far'] for p in w['stages'].values()),
                   rejecting_workers=w['coverage']['workers_rejecting'])
        return ret
    return dict(program=PROGRAM,roots_sha256=NAMES,stages=stages,roots=len(roots),counts=COUNTS,
                graph=data(old_dir/'graph/summary.json')['distinct_edges'],export_sha256=a['coverage']['export']['export_sha256'],
                archived=summary(a),extraction=summary(b),raw_files_equal=84-len(differences),
                raw_files_different=differences,changed_lean_outputs=col_diff,
                changed_binaries=changed_bins,signature_log_sha256=a['index']['signatures.log'])
def explain(base,new_dir,c):
    """Account for the recorded differences. This test is specific to the two archived runs."""
    old,new=base/'logs',new_dir
    names={k+'.json' for k in STAGES}
    checks={'leanchecker',*DRIVERS}
    delta=names|{'run.json','coverage.json','graph/modules.tsv','build.log'}|{s+'.log' for s in checks}
    ensure(set(c['raw_files_different'])==delta,'unclassified or different set of changed files')
    ensure(not c['changed_binaries'],'binaries changed')
    def unchanged(a,b,allowed,s):
        diff={k for k in a if a[k]!=b.get(k)}
        ensure(set(a)==set(b) and diff<=allowed,'unexplained fields in '+s)
    stats={'session','start','end','elapsed','maxrss_children_so_far'}
    for name in sorted(names):
        extra={'length','raw_sha256','sha256'} if name in ('build.json','leanchecker.json') else set()
        unchanged(data(old/name),data(new/name),stats|extra,name)
    unchanged(data(old/'run.json'),data(new/'run.json'),{'session','start','updated','elapsed'},'run')
    x,y=(data(root/'coverage.json') for root in (old,new))
    unchanged(x,y,{'checks','modules_sha256'},'coverage')
    for s in DRIVERS:
        unchanged(x['checks'][s],y['checks'][s],{'report'},s)
    def lake(root):
        txt=(root/'build.log').read_text(encoding='utf-8')
        last='Build completed successfully (9883 jobs).\n'
        ensure(txt.endswith(last),'build footer')
        txt=txt[:-len(last)]
        pattern=r'(?m)^([✔⚠ℹ] )\[\d+/\d+\] Built (\S+) \([\d.]+m?s\)$'
        found=list(re.finditer(pattern,txt))
        ensure(len(found)==952 and found[0].start()==0,'build header or count')
        blocks={}
        for i,m in enumerate(found):
            end=found[i+1].start() if i+1<len(found) else len(txt)
            ensure(m[2] not in blocks,'duplicate Lake module')
            blocks[m[2]]=(m[1],txt[m.end():end])
        return blocks
    ensure(lake(old)==lake(new),'different compiler diagnostics for a module')
    def messages(root,s):
        t=(root/(s+'.log')).read_text(encoding='utf-8')
        if s=='leanchecker':
            return re.sub(r'(?m)^(END \S+ \d+ elapsed )[\d.]+$',r'\1TIME',t)
        t=re.sub(r'\A# \d{4}-\d\d-\d\d \d\d:\d\d UTC ', '# UTC ',t)
        if s=='nanoda':
            return re.sub(r"(?m)^(thread 'thread_\d+' )\(\d+\) panicked",r'\1panicked',t)
        t=re.sub(r'(?m)^(checked \d+ declarations in )\d+ ms$',r'\1TIME ms',t)
        return re.sub(r'(?m)^(closure:.*: lean4lean took )\d+$',r'\1TIME',t)
    for s in sorted(checks):
        ensure(messages(old,s)==messages(new,s),'different diagnostics in '+s)
    return ('All 37 differing records accounted for. The 952 Lake message blocks match by module. '
            'Replay and checker messages match after isolating times and numeric thread IDs. '
            'For embedded paths in the original binary objects see objetos.tsv.')

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,default=here.parent/'1167')
    parser.add_argument('--new',type=Path,default=here/'logs')
    parser.add_argument('--json',action='store_true')
    parser.add_argument('--explain',action='store_true',help='check the exact changes in this recorded pair')
    args=parser.parse_args()
    c=contrast(args.base,args.new)
    if args.explain:
        note=explain(args.base,args.new,c)
    if args.json:
        print(json.dumps(c,indent=2,sort_keys=True,ensure_ascii=False))
    else:
        print('Recorded local checks compared. No proof was run by this inspection.')
        print('Archived session',c['archived']['session'],'extraction',c['extraction']['session'])
        print(len(c['stages']),'stages with exit 0 in each run,',c['roots'],'roots,',c['graph'],'edges')
        print('Unchanged raw records',c['raw_files_equal'],'of 84. Use --json for all differences.')
        print('Changed Lean outputs',c['changed_lean_outputs'],'changed executable digests',list(c['changed_binaries']))
        if args.explain: print(note)
