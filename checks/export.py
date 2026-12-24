"""Audit lean4export 3.1.0, record all declarations, and make two local negative controls.

The first control replaces precisely one type index. The second replaces an
application argument reference from bound variable 0 to bound variable 1.
Because expressions are shared, its reverse dependency cone must reach exactly
one declaration. All unmodified lines are copied byte for byte.
"""
from array import array
from pathlib import Path
import copy, json, os, sys
from protocol import ALLOWED, PRINCIPAL,CERT, require, run, roots,sha, output

TARGET=PRINCIPAL[0]
WEAK=CERT+'weaken_consistency'

def decls(x):
    if 'inductive' in x:
        for group,kind in [('types','ind'),('ctors','ctor'),('recs','rec')]:
            for o in x['inductive'][group]:
                yield kind,o
    elif set(x).isdisjoint({'ie','il','in','meta'}):
        require(len(x)==1,'bad declaration')
        (k,v),=x.items()
        require(k in ('thm','opaque','def','axiom','quot'),'unknown format '+k)
        yield k,v

def kids(x):
    for k,fields in (('lam',('type','body')),('forallE',('type','body')),('letE',('type','value','body')),
                     ('app',('fn','arg')),('proj',('struct',)),('mdata',('expr',))):
        if k in x: return [x[k][field] for field in fields]
    require(not set(x).isdisjoint({'bvar','sort','const','natVal','strVal'}),'unknown expression')
    return []

def inspect(source,logs):
    work=source.parent
    names={0:''}; offsets=array('Q')
    false=None; theorem=None; theoremOffset=None; weak=None
    declarations={}
    pos=0
    with source.open('rb') as f:
        for line in f:
            start=pos; pos+=len(line)
            if b'"ie":' in line:
                offsets.append(start)
                if false is None and b'"const":' in line:
                    x=json.loads(line)
                    if names[x['const']['name']]=='False': false=x['ie']
                continue
            if b'"il":' in line: continue
            x=json.loads(line)
            if start==0:
                meta=x['meta']
                require(meta['format']['version']=='3.1.0' and meta['lean']['version']=='4.34.1','wrong export version')
                continue
            if 'in' in x:
                k=x.get('str',x.get('num'))
                prefix=names[k['pre']]
                name=str(k.get('str',k.get('i')))
                names[x['in']]=prefix+'.'+name if prefix else name
                continue
            for kind,o in decls(x):
                n=names[o['name']]
                require(n not in declarations,'duplicate declaration '+n)
                require(not o.get('isUnsafe',False),'untrusted '+n)
                declarations[n]=kind
                if kind=='axiom': require(n in ALLOWED,'forbidden postulate '+n)
                if n==TARGET: theorem=x; theoremOffset=start
                if n==WEAK: weak=o
    for n in roots(): require(declarations.get(n)=='thm','export missing theorem '+n)
    require(weak is not None and false is not None and theorem is not None,'missing control reference')
    require(theorem['thm']['type']!=false,'type control already False')
    with source.open('rb') as f:
        def at(j):
            f.seek(offsets[j])
            v=json.loads(f.readline())
            require(v['ie']==j,'nonconsecutive expression IDs')
            return v
        v=at(weak['value']); arity=0
        while 'lam' in v:
            arity+=1; v=at(v['lam']['body'])
        inner=at(v['app']['fn'])
        i=inner['ie']; j=v['app']['arg']
        require(arity==4 and at(inner['app']['arg'])['bvar']==0 and at(j)['bvar']==1 and j<i,
                'wrong argument mutation shape')
    bad=copy.deepcopy(theorem); bad['thm']['type']=false
    wrong=copy.deepcopy(inner); wrong['app']['arg']=j
    affected=set(); changed=[]; pos=0
    def encoded(obj): return json.dumps(obj,ensure_ascii=False,separators=(',',':')).encode()+b'\n'
    with source.open('rb') as f,(work/'wrongtype.ndjson').open('wb') as a,(work/'wrongarg.ndjson').open('wb') as b:
        for line in f:
            start=pos; pos+=len(line)
            a.write(encoded(bad) if start==theoremOffset else line)
            b.write(encoded(wrong) if start==offsets[i] else line)
            if start<offsets[i]: continue
            x=json.loads(line)
            if 'ie' in x:
                if x['ie']==i or not affected.isdisjoint(kids(x)): affected.add(x['ie'])
            else:
                for kind,o in decls(x):
                    if not affected.isdisjoint([o['type'],o.get('value'),*(r['rhs'] for r in o.get('rules',[]))]):
                        changed.append(names[o['name']])
    require(changed==[WEAK],'argument control affects '+repr(changed))
    inv=logs/'nanoda.names'
    inv.write_text(''.join(n+'\t'+k+'\n' for n,k in sorted(declarations.items())))
    summary={'metadata':meta,'roots':len(roots()),'count':len(declarations),'expressions':len(offsets),
      'inventory_sha256':sha(inv),'export_sha256':sha(source),
      'type_control':{'target':TARGET,'old':theorem['thm']['type'],'new':false,'sha256':sha(work/'wrongtype.ndjson')},
      'argument_control':{'target':WEAK,'expression':i,'old':inner['app']['arg'],'new':j,'bvar_before':0,'bvar_after':1,
                          'affected':changed,'sha256':sha(work/'wrongarg.ndjson')}}
    output(summary,logs/'nanoda-export.json')
    print('EXPORTED',len(declarations),'declarations with',len(roots()),'roots')
    print('type control affects',TARGET)
    print('argument control affects',WEAK,'only')

if __name__=='__main__': run(lambda:inspect(Path(sys.argv[1]),Path(sys.argv[2])))
