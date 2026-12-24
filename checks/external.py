"""Reconstruct the small, pinned import closure from public git objects.

The work tree is never checked out. No remote build script is executed.
An existing repository at SOURCE_CACHE/<name> can supply all objects offline.
"""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys
BASE = Path(__file__).resolve().parents[1]
OUT = BASE/'external'/'checkinternal'
CACHE = Path(os.environ.get('SOURCE_CACHE', BASE/'external'/'git')).resolve()
LOCK = BASE/'checks'/'external.tsv'
PINS = {
 'YesMetaZFC':('lanxinge/YesMetaZFC','fdf328e5e071457225cbe981b98f7091b7e341b5'),
 'InfinitaryCombinatorics':('EgoFakeFantasy/InfinitaryCombinatorics','eea0fcdd451ca92872409ec69bb4d41f6d5fe119'),
}
def sha(b): return hashlib.sha256(b).hexdigest()

def need(b,reason):
    if not b: raise SystemExit('external: '+reason)

def adapt(path, raw):
    s=raw.decode()
    if path.endswith('/Tactic/Balance.lean'):
        i=s.index('/-- 只为显示建议省去')
        j=s.index('private inductive Mode where',i)
        s=s[:i]+'''-- Local port to Lean 4.34.1. No TryThis.isValidTactic in this version.
-- Do not offer the optional shortened tactic suggestion.
private def suggest_short (_saved : Tactic.SavedState) (_e : Expr) : TacticM Bool :=
  return false

'''+s[j:]
    if path.endswith('/DSL/SetTheory/Surface.lean'):
        need(s.count('first | decide +kernel | native_decide')==1,path)
        s='-- Local port. Require kernel reduction for the closure check.\n'+s.replace('first | decide +kernel | native_decide','decide +kernel')
    if path in ['YesMetaZFC/SetTheory/Axioms/'+p+'.lean' for p in ['ZF','ZFC','KP','KPInduction']]:
        a='inductive Axiom : Definitional.Project.Theory where'
        need(s.count(a)==1,path)
        s='-- Local port. Spell out the theory abbreviation in the inductive header for F0.\n'+s.replace(a,
           'inductive Axiom : Definitional.Project.Sentence → Prop where')
    return s.encode()

def download(name, paths):
    repo, rev = PINS[name]
    folder=CACHE/name
    url='https://github.com/'+repo
    if not folder.exists():
        need('SOURCE_CACHE' not in os.environ, 'offline cache missing '+name)
        folder.mkdir(parents=True)
        subprocess.run(['git','init','-q','--bare',folder],check=True)
    git=['git','-c','core.hooksPath=/dev/null','-C',str(folder)]
    if subprocess.run(git+['cat-file','-e',rev+'^{commit}'],stderr=subprocess.DEVNULL).returncode:
        need('SOURCE_CACHE' not in os.environ, 'offline cache missing '+rev)
        subprocess.run(git+['fetch','--no-tags','--depth=1',url,rev],check=True)
    print('reading',name,rev,len(paths),'blobs')
    batch=''.join(rev+':'+p+'\n' for p in paths).encode()
    data=subprocess.check_output(git+['cat-file','--batch'],input=batch)
    i=0
    for p in paths:
        j=data.index(b'\n',i)
        hdr=data[i:j].split()
        need(len(hdr)==3 and hdr[1]==b'blob','missing blob '+p)
        i=j+1+int(hdr[2])
        yield p,data[j+1:i]
        need(data[i:i+1]==b'\n','bad git batch')
        i+=1
    need(i==len(data),'excess git data')

def deposit(p,b,check):
    path=OUT/p
    need(not path.is_symlink() and path.resolve().is_relative_to(OUT.resolve()),'bad path '+p)
    if path.exists():
        need(path.read_bytes()==b,'different existing file '+p)
    else:
        need(not check,'missing '+p)
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(b)

def main(check=False):
    lock={}
    for line in LOCK.read_text().splitlines()[1:]:
        repo,path,old,new=line.split('\t')
        need(repo in PINS and re.fullmatch(r'(?:YesMetaZFC|Jensen)/[\w/]+\.lean|LICENSE|NOTICE',path) and
             (repo,path) not in lock,'invalid entry '+path)
        lock[repo,path]=(old,new)
    roots=sorted(Path(p).stem for repo,p in lock if p.startswith('Jensen/'))
    need(len(lock)==507 and len(roots)==102,'wrong manifest cardinality')
    expected=set()
    for repo in PINS:
        paths=sorted(p for r,p in lock if r==repo)
        if not check:
            for p,b in download(repo,paths):
                out=adapt(p,b) if repo=='YesMetaZFC' else b
                need((sha(b),sha(out))==lock[repo,p],'sha256 mismatch '+p)
                path=p if p.endswith('.lean') else repo+'-'+p
                deposit(path,out,False)
        for p in paths:
            path=p if p.endswith('.lean') else repo+'-'+p
            t=OUT/path
            need(not t.is_symlink() and t.is_file() and t.resolve().is_relative_to(OUT.resolve())
                 and sha(t.read_bytes())==lock[repo,p][1],'unverified '+p)
            if path.endswith('.lean'): expected.add(path)
    actual={str(f.relative_to(OUT)) for f in OUT.rglob('*.lean') if '.lake' not in f.parts}
    need(expected==actual,'added or missing external sources '+repr(sorted(expected^actual)))
    manifest='''name = "CheckInternal"
[leanOptions]
pp.unicode.fun = true
relaxedAutoImplicit = false
maxSynthPendingDepth = 3

[[lean_lib]]
name = "YesMetaZFC"

[[lean_lib]]
name = "CheckJensen"
srcDir = "Jensen"
roots = '''+json.dumps(roots)+'\n'
    deposit('lakefile.toml',manifest.encode(),check)
    deposit('lean-toolchain',(BASE/'lean/lean-toolchain').read_bytes(),check)
    deposit('lake-manifest.json',b'''{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "CheckInternal",
 "lakeDir": ".lake",
 "fixedToolchain": false}
''',check)
    print('pinned source verification OK',len(expected),'modules,',sum(a!=b for a,b in lock.values()),'modified,',len(roots),'unmodified Jensen sources')
    print('lock sha256',sha(LOCK.read_bytes()))

if __name__=='__main__':
    need(sys.argv[1:] in ([],['--check']),'usage: external.py [--check]')
    main(bool(sys.argv[1:]))
