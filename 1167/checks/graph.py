"""Validate Fresh.lean output, extract the transitive subgraphs and store compact TSV."""
from collections import Counter, defaultdict, deque
from pathlib import Path
import gzip, io, re, sys
from protocol import ALLOWED, BASE, CERT, PRINCIPAL, CLOSED, exact_names, output, require, roots, run

FO='Erdos1167.FO.'
OAI='OAI.PartitionConsistency.'
SC=CERT+'SC'
T=[OAI+'SetLanguage.ZF',OAI+'SetLanguage.AC']
Q=FO+'Q'
REQUIRED={PRINCIPAL[0]:[PRINCIPAL[1],CERT+'assemble'],
 PRINCIPAL[1]:[PRINCIPAL[2],PRINCIPAL[3],CERT+'weaken_consistency'],
 PRINCIPAL[2]:[CERT+'positive_consistency','Puente.Enlace.witness','Puente.Walk.nsu',
    'Puente.Reading.faithful','InfinitaryCombinatorics.Jensen.Square.constructible',
    'YesMetaZFC.SetTheory.InnerModel.js_gch_l'],
 PRINCIPAL[3]:[OAI+'Completeness.consistent_iff_has_countable_model',
    SC,'Puente.counterexample','Puente.internal_super','Puente.Cohen.three',
    'Puente.Mag.Levels.triples_magidor','Puente.Reading.reject_pairs','Puente.Reading.accept_triples'],
 SC:[CERT+'Measure.'+s for s in ('global','fine','complete','small','ultra','normal')]}
EXCLUDE={PRINCIPAL[2]:[SC,'Puente.counterexample'],PRINCIPAL[4]:[SC,'Puente.counterexample'],
 PRINCIPAL[3]:['Puente.Founded','Puente.StableOmega','Puente.Enlace.witness'],
 SC:[Q,FO+'CohenSupercompact',OAI+'Consistent',OAI+'Derives',*PRINCIPAL,'Puente.counterexample'],
 Q:[SC,FO+'CohenSupercompact',*PRINCIPAL]}
for name in PRINCIPAL:
    REQUIRED.setdefault(name,[]).extend([Q,*T,OAI+'Consistent',OAI+'Derives'])
    EXCLUDE.setdefault(name,[]).append(FO+'CohenSupercompact')

DEG=CERT+'Finite.Degree'
LIMIT=CERT+'Local.Hyp'
FINITE=CERT+'Finite.'
LOCAL=CERT+'Local.'
B='Puente.Bounded.'
MEASURES=[CERT+'Measure.'+s for s in ('fine','complete','small','ultra','normal')]
REQUIRED.update({
    DEG:[CERT+'Finite.layers',CERT+'Local.oneMeasure',*MEASURES],
    LIMIT:[CERT+'Local.limitAt',CERT+'Local.oneMeasure',*MEASURES],
    FINITE+'negative':[DEG,FINITE+'profile',B+'Finite.counter',B+'Finite.carry',
        B+'Collapse.sch','Puente.Cohen.three','Puente.Mag.Levels.triples_magidor',
        'Puente.Reading.reject_pairs','Puente.Reading.accept_triples'],
    FINITE+'joint':[PRINCIPAL[2],FINITE+'negative'],
    FINITE+'independence':[FINITE+'joint',CERT+'assemble'],
    FINITE+'no_gch':[DEG,FINITE+'profile',B+'Finite.Profile.gap','Puente.Enlace.CHall'],
    FINITE+'retained':[SC,FINITE+'profile_high',B+'Slice.unbounded',B+'small_super','Puente.Enlace.CHall'],
    FINITE+'separation':[DEG,LIMIT,SC,B+'Slice.truncate',B+'Slice.Segment.zfc'],
    FINITE+'separate_degrees':[DEG,B+'Slice.cut_degree',B+'Slice.smaller',B+'Slice.Segment.zfc'],
    LOCAL+'negative':[LIMIT,B+'counter',B+'Reflection.witness',B+'cohen'],
})
for name in CLOSED[len(PRINCIPAL):]:
    REQUIRED.setdefault(name,[]).extend([Q,*T,OAI+'Consistent',OAI+'Derives'])
    EXCLUDE.setdefault(name,[]).append(FO+'CohenSupercompact')
for name in (DEG,LIMIT):
    EXCLUDE[name]=[SC,Q,FO+'CohenSupercompact',OAI+'Consistent',OAI+'Derives',*CLOSED,
        'Puente.counterexample',B+'Finite.counter',CERT+'Measure.global']
for name in (FINITE+'negative',FINITE+'no_gch',LOCAL+'negative'):
    EXCLUDE[name].extend([SC,'Puente.Enlace.witness','Puente.Founded','Puente.StableOmega'])
for name in (FINITE+'negative',FINITE+'no_gch'):
    EXCLUDE[name].extend([LIMIT,LOCAL+'negative',PRINCIPAL[3]])
EXCLUDE[LOCAL+'negative'].extend([B+'Collapse.sch',DEG])
EXCLUDE[Q].extend([DEG,LIMIT])
EXCLUDE[SC].extend([DEG,LIMIT])

def tsv(path,columns):
    with path.open() as f:
        require(next(f).strip().split('\t')==columns.split(),'invalid header '+path.name)
        for i,line in enumerate(f,2):
            v=line.rstrip('\n').split('\t')
            require(len(v)==len(columns.split()) and all(v),f'{path.name}:{i} invalid fields')
            yield v

def closure(adj,root):
    pred={root:None}; q=deque([root])
    while q:
        n=q.popleft()
        for v in adj[n]:
            if v not in pred:
                pred[v]=n
                q.append(v)
    return pred

def route(pred,v):
    result=[]
    while v is not None:
        result.append(v); v=pred[v]
    return result[::-1]

def process(src,out,probe=False):
    rt=roots()
    rows={}
    for n,*r in tsv(src/'nodes.tsv','name module kind instance class levels'):
        require(n not in rows,'ambiguous name '+n)
        rows[n]=r
    names=sorted(rows); idx={n:i for i,n in enumerate(names)}
    ax={n for n in names if rows[n][1]=='postulate'}
    require(ax<=ALLOWED,'axioms outside allowlist '+str(ax-ALLOWED))
    for n in rt: require(n in idx and rows[n][1]=='thm','not a compiled theorem '+n)
    for n in CLOSED: require(rows[n][2:]==['false','false','0'],'unexpected instance, class or universe argument '+n)
    arcs=[set() for _ in names]
    raw=0
    for u,r,v in tsv(src/'edges.tsv','from role to'):
        require(u in idx and v in idx,'unknown endpoint '+u+' -> '+v)
        arcs[idx[u]].add((idx[v],sys.intern(r)))
        raw+=1
    require(rows.get('Puente.ruleU',[None,None])[1]=='opaque','missing compiled syntax witness')
    compiled={names[v] for v,r in arcs[idx['Puente.ruleU']] if r=='value'}
    require({'Puente.Uni.bd','Puente.Uni.phi','Puente.ruleU._proof_1','Puente.ruleU._proof_2'}<=compiled,
            'opaque syntax body was omitted')
    log=(src/'fresh.log').read_text()
    if not probe:
        exact_names(re.findall(r'^REPLAYED (\S+)$',log,re.M),rt,'fresh kernel')
        exact_names(re.findall(r'^BINDER (\S+) levels=0 explicit=1 implicit=0 instances=0$',log,re.M),
            CLOSED,'toplevel binders')
        require(log.count('FRESH OK roots=%d declarations=%d'%(len(rt),len(rows)))==1,'fresh replay incomplete')
        require('REJECTED '+PRINCIPAL[0]+' declTypeMismatch' in log and
                'REJECTED '+CERT+'weaken_consistency appTypeMismatch' in log,'missing rejection')
    require('GRAPH roots=%d declarations=%d references=%d '%(len(rt),len(rows),raw) in log,'graph count mismatch')
    adj=[sorted({v for v,r in a}) for a in arcs]
    found=set(); summary=[]; paths={}; bits=[0]*len(names)
    for n in [*rt,DEG,LIMIT,SC,Q]:
        require(n in idx,'missing '+n)
        p=closure(adj,idx[n])
        if n in rt: found.update(p)
        if n in PRINCIPAL:
            bit=1<<PRINCIPAL.index(n)
            for i in p: bits[i] |=bit
        counts=Counter(rows[names[v]][1] for v in p)
        used=sorted(a for a in ax if idx[a] in p)
        summary.append('\t'.join(map(str,[n,len(p),counts['thm'],counts['ind'],counts['opaque'],','.join(used)])))
        for v in REQUIRED.get(n,[]):
            require(v in idx and idx[v] in p,'missing dependency '+v+' of '+n)
            paths.setdefault(n,{})[v]=[names[k] for k in route(p,idx[v])]
        for v in EXCLUDE.get(n,[]):
            require(v not in idx or idx[v] not in p,'unexpected dependency '+v+' of '+n)
    require(len(found)==len(names),'unreachable nodes')
    if probe:
        print('PROBE ONLY, NO KERNEL ACCEPTANCE')
        print('\n'.join(summary[:5]+summary[-2:]))
        return
    out.mkdir(exist_ok=True,parents=True)
    (out/'roots.tsv').write_text('root\tdeclarations\ttheorems\tinductives\topaques\tpostulates\n'+'\n'.join(summary)+'\n')
    output(paths,out/'paths.json')
    with (out/'nodes.tsv').open('w') as f:
        f.write('id\tname\tmodule\tkind\tinstance\tclass\tlevels\troots_bitmask\n')
        for i,n in enumerate(names): f.write('\t'.join([str(i),n,*rows[n],str(bits[i])])+'\n')
    with (out/'edges.tsv.gz').open('wb') as rawFile:
        with gzip.GzipFile(filename='',fileobj=rawFile,mode='wb',mtime=0,compresslevel=5) as z:
            with io.TextIOWrapper(z,encoding='utf8',newline='\n') as f:
                f.write('from\trole\tto\n')
                for i,a in enumerate(arcs):
                    f.writelines(f'{i}\t{role}\t{j}\n' for j,role in sorted(a))
    stats={'raw_references':raw,'distinct_edges':sum(map(len,arcs)),
         'nodes':len(names),'roots':len(rt),'axioms':sorted(ax),
         'kinds':Counter(r[1] for r in rows.values()),'shared_positive_negative':sum((b&12)==12 for b in bits),
         'only_positive':sum((b&12)==4 for b in bits),'only_negative':sum((b&12)==8 for b in bits),
         'nodes_by_module':Counter(r[0] for r in rows.values()),'bits':dict(zip(PRINCIPAL,[1,2,4,8,16]))}
    output(stats,out/'summary.json')
    print('\n'.join(summary[:5]+summary[-2:]))
    print('GRAPH OK',len(rt),'roots,',len(names),'nodes,',stats['distinct_edges'],'arcs')

if __name__=='__main__':
    run(lambda:process(Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3:]==['--probe']))
