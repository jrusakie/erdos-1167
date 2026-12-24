"""Populate *new* source folders from exact commits. Never reset a checkout.

SOURCE_CACHE is optional. When provided it must contain the pinned objects
and all git fetches use local repositories only.
"""
import json, os, re, subprocess, sys
from pathlib import Path
from protocol import BASE, require, run

CHECKERS={
 'lean4lean': ('digama0/lean4lean','d51e8adaabaaed19d838adbece49757d2a770b3c'),
 'nanoda_lib':('ammkrn/nanoda_lib','7aa17cf6d5aca6a298db935f5a317076db2d1e25'),
 'lean4export':('leanprover/lean4export','076e8e57707e813375e8f9da8bf989799ace9680')}
def git(folder,*args,out=False):
    p=subprocess.run(['git','-c','core.hooksPath=/dev/null','-c','advice.detachedHead=false',
                      '-C',str(folder),*args],check=True,capture_output=out,text=True)
    return p.stdout.strip() if out else ''
def fetch(name,folder,url,rev,check_only=False):
    require(re.fullmatch('[a-f0-9]{40}',rev) and url.startswith('https://github.com/'),
            'expected a pinned public repository '+name)
    if not folder.exists():
        require(not check_only,'missing dependency '+name)
        source=url
        if 'SOURCE_CACHE' in os.environ:
            src=Path(os.environ['SOURCE_CACHE']).resolve()/name
            if name=='batteries' and not src.exists(): src=BASE/'lean/.lake/packages/batteries'
            require(src.is_dir(),'missing offline source '+name)
            require(git(src,'rev-parse',rev+'^{commit}',out=True)==rev,'offline source version '+name)
            source=str(src)
        folder.mkdir(parents=True)
        git(folder,'init','-q')
        git(folder,'remote','add','origin',url)
        git(folder,'fetch','-q','--no-tags','--depth=1',source,rev)
        git(folder,'checkout','-q','--detach',rev)
    require(git(folder,'rev-parse','HEAD',out=True)==rev,'wrong commit of '+name)
    require(git(folder,'remote','get-url','origin',out=True)==url,'wrong origin of '+name)
    require(not git(folder,'status','--porcelain','--untracked-files=normal',out=True),'modified sources of '+name)
    print('PIN',name,rev,git(folder,'rev-parse','HEAD^{tree}',out=True),url,flush=True)
def packages(root,check_only=False):
    man=json.loads((root/'lake-manifest.json').read_text())
    for p in man['packages']:
        if p['type']=='path':
            require(p['name']=='CheckInternal' and p['dir']=='../external/checkinternal','unrecognized path dependency')
            continue
        require(p['type']=='git' and re.fullmatch('[a-zA-Z0-9_-]+',p['name']),'bad Lake entry')
        fetch(p['name'],root/man['packagesDir']/p['name'],p['url'],p['rev'],check_only)
def checker(name,work):
    repo,rev=CHECKERS[name]
    root=work/name
    require(not root.exists(),'checker workspace already used '+name)
    fetch(name,root,'https://github.com/'+repo,rev)
    if name=='lean4lean': packages(root)
def main():
    if sys.argv[1] in CHECKERS: checker(sys.argv[1],Path(sys.argv[2]).resolve())
    else:
        require(sys.argv[1] in ['lean','bridge'],'unknown project')
        packages(BASE/sys.argv[1],sys.argv[2:]==['--check'])
if __name__=='__main__': run(main)
