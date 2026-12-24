"""Link declarations to the actual imported source and olean files."""
import csv, json, os, sys
from pathlib import Path
from collections import Counter
from protocol import exact_names, require, run, sha
from replay import HOME,DEP,modules,library,get,files

def run_modules(folder):
    local,ext=modules()
    actual=files(library(HOME))
    exact_names(actual,local,'installed modules')
    built=files(library(DEP))
    exact_names(built,ext,'external olean set')
    core=Path(get('lean','--print-prefix'))
    deps=HOME/'.lake/packages'
    with (folder/'nodes.tsv').open() as t:
        counts=Counter(r['module'] for r in csv.DictReader(t,delimiter='\t'))
    n=0
    with (folder/'modules.tsv').open('w') as w:
        w.write('module\tdeclarations\tprovider\tsource\tsource_sha256\tolean_sha256\tserver_sha256\tprivate_sha256\n')
        for m in sorted(set(local)|set(counts)|set(built)):
            rel=Path(*m.split('.'))
            if m in local: provider='project'; s=local[m]; base=HOME; lib=library(HOME)
            elif m in ext:
                provider='YesMetaZFC' if m.startswith('YesMetaZFC.') else 'Jensen'
                s=ext[m]; base=DEP; lib=library(DEP)
            else:
                first=m.split('.')[0]
                if first in ('Init','Lean','Std'):
                    provider='lean4'; base=core/'src/lean'; lib=core/'lib/lean'
                else:
                    provider={'Mathlib':'mathlib','Batteries':'batteries'}.get(first)
                    require(provider is not None,'unmapped module '+m)
                    base=deps/provider; lib=library(base)
                s=base/rel.with_suffix('.lean')
            o=lib/rel.with_suffix('.olean')
            require(s.is_file() and o.is_file(),'missing source or olean for '+m)
            hashes=[sha(p) if p.is_file() else '-' for p in (s,o,o.with_suffix('.olean.server'),o.with_suffix('.olean.private'))]
            w.write('\t'.join([m,str(counts[m]),provider,str(s.relative_to(base)),*hashes])+'\n')
            n+=1
    print('MAPPED',len(counts),'graph modules,',len(local),'project modules,',len(built),'external modules,',n,'distinct modules')
if __name__=='__main__': run(lambda:run_modules(Path(sys.argv[1])))
