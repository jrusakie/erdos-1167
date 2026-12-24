"""Invoke the installed leanchecker, checking its actual verbose inventory.

Limit concurrency to one. Each group uses a separate process. The Jensen/YesMetaZFC
build has no Mathlib imports and is replayed with Lean's core and that package alone.
"""
from pathlib import Path
import os, re, subprocess, sys, time
from protocol import BASE, exact_names, require, run, sha

HOME=BASE/'lean'
DEP=BASE/'external/checkinternal'
def get(*cmd):
    return subprocess.check_output(cmd,cwd=HOME,text=True).strip()

def modules():
    local={}
    for folder in ('Transfer','Erdos1167','FirstOrder','vendor/OAI','vendor/ForcingToolkit',
                   'vendor/Puente','Certificado','Enlace','Fragmento'):
        root=HOME/'vendor' if 'vendor/' in folder else HOME
        for p in (HOME/folder).rglob('*.lean'):
            local['.'.join(p.relative_to(root).with_suffix('').parts)]=p
    local['Erdos1167']=HOME/'Erdos1167.lean'
    ext={}
    for folder in ('YesMetaZFC','Jensen'):
        root=DEP if folder=='YesMetaZFC' else DEP/'Jensen'
        for p in (DEP/folder).rglob('*.lean'):
            ext['.'.join(p.relative_to(root).with_suffix('').parts)]=p
    require(not set(local)&set(ext) and len(ext)==503 and len(local)>350,'unexpected library inventory')
    return local,ext

def files(root):
    return ['.'.join(p.relative_to(root).with_suffix('').parts) for p in root.rglob('*.olean')]

def library(root): return root/'.lake/build/lib/lean'

def replay(groups=None):
    local,ext=modules()
    actual=files(library(HOME))
    exact_names(actual,local,'project olean set')
    compiled=files(library(DEP))
    exact_names(compiled,ext,'external olean set')
    prefix=Path(get('lean','--print-prefix'))
    exe=prefix/'bin'/'leanchecker'
    print('leanchecker sha256',sha(exe),flush=True)
    env=dict(os.environ,LEAN_ABORT_ON_PANIC='1',LEAN_NUM_THREADS='1')
    projectPath=get('lake','env','printenv','LEAN_PATH')
    allseen=[]
    def invoke(args,expected,path):
        print('BEGIN',args[0],len(expected),'modules',flush=True)
        started=time.monotonic()
        result=subprocess.run([exe,'-v',*args],cwd=HOME,env=dict(env,LEAN_PATH=path),
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(result.stdout,end='',flush=True)
        require(result.returncode==0,'leanchecker failure in '+args[0])
        require('PANIC' not in result.stdout and 'found a problem' not in result.stdout,'replay error')
        seen=re.findall(r'^replaying (\S+)$',result.stdout,re.M)
        exact_names(seen,expected,'leanchecker '+args[0])
        allseen.extend(seen)
        print('END',args[0],len(seen),'elapsed',round(time.monotonic()-started,2),flush=True)
    packages=sorted({n.split('.')[0] for n in local},key=lambda p:(p=='Certificado',p))
    for group in packages:
        if groups and group not in groups: continue
        required=sorted(n for n in local if n.split('.')[0]==group)
        invoke([group],required,projectPath)
    if not groups or 'external' in groups:
        yes=sorted(n for n in compiled if n.startswith('YesMetaZFC.'))
        jensen=sorted(set(compiled)-set(yes))
        require(len(yes)==401 and len(jensen)==102,'incomplete external closure')
        p=str(library(DEP).resolve())
        invoke(['YesMetaZFC'],yes,p)
        invoke(jensen,jensen,p)
    if groups:
        print('PARTIAL replay of',len(allseen),'modules')
    else:
        exact_names(allseen,[*local,*compiled],'all replayed modules')
        print('LEANCHECKER OK','project',len(local),'dependencies',len(compiled),'total',len(allseen))

if __name__=='__main__': run(lambda:replay(sys.argv[1:]))
