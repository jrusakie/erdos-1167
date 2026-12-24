"""Reproducible program inventory. Used before and after each full verification."""
import os, re, sys
from pathlib import Path
from protocol import BASE,require,exact_names,sha,run

def code(base=BASE):
    paths=['verify.sh']
    for group in ('lean','checker','checks','bridge'):
        for loc,dirs,files in os.walk(base/group):
            dirs[:]=sorted(t for t in dirs if t not in ('.lake','.git','__pycache__','random-test'))
            for name in sorted(files):
                if name in ('.gitignore','.DS_Store') or name.endswith(('.md','.pyc')): continue
                p=Path(loc)/name
                require(not p.is_symlink() and p.is_file(),'unsupported input '+name)
                paths.append(str(p.relative_to(base)))
    return sorted(paths)

def read_lock(file):
    known={}
    for line in file.read_text().splitlines():
        m=re.fullmatch('([0-9a-f]{64})  (.+)',line)
        require(m and m[2] not in known,'malformed or duplicate digest '+line)
        p=Path(m[2])
        require(not p.is_absolute() and '..' not in p.parts,'invalid inventory path')
        known[m[2]]=m[1]
    require(bool(known),'empty inventory')
    return known

def verify(file,paths=None):
    known=read_lock(file)
    if paths is not None: exact_names(known,paths,file.name)
    root=file.parent.resolve()
    for path,expected in known.items():
        p=root/path
        require(not p.is_symlink() and p.resolve().is_relative_to(root) and p.is_file(),'missing file '+path)
        require(sha(p)==expected,'hash mismatch '+path)
    print('INVENTORY',file.name,'verified',len(known),sha(file),flush=True)

def release_files(root):
    """Include documentation and canonical evidence. Skip only local state."""
    excluded={'.git','.verify','lean/.lake','bridge/.lake'}
    paths=[]
    for loc,dirs,files in os.walk(root):
        prefix=Path(loc).relative_to(root)
        dirs[:]=sorted(t for t in dirs if str(prefix/t) not in excluded)
        for d in dirs:
            require(not (root/prefix/d).is_symlink(),'symlink in release '+str(prefix/d))
        for name in sorted(files):
            path=str(prefix/name)
            if name=='.DS_Store' or path=='SHA256SUMS': continue
            paths.append(path)
    return sorted(paths)

def release(root):
    index=root/'SHA256SUMS'
    require(index.is_file() and not index.is_symlink(),'missing SHA256SUMS')
    verify(index,release_files(root))

def write(file,paths):
    data=''.join(sha(file.parent/p)+'  '+p+'\n' for p in paths)
    file.write_text(data)

if __name__=='__main__': run(lambda:verify(BASE/'CODE.sha256',code()))
