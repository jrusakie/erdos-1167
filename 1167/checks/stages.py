"""One new, non-overwriting report directory per verification. No success on stdout alone."""
import csv, datetime, hashlib, json, os, platform, re, resource, secrets, shutil, subprocess, sys, tempfile, time
from pathlib import Path
import axiom_lists, judge
from protocol import BASE,PRINCIPAL,ALLOWED,exact_names,require,roots,output,sha,run,Rejected

PY=sys.executable
LEAN=BASE/'lean'
BRIDGE=BASE/'bridge'
def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def tool(command,cwd=LEAN):
    return subprocess.check_output(command,text=True,cwd=cwd,stderr=subprocess.STDOUT).strip()

def env_info():
    v=tool(['lean','--version'])
    require('version 4.34.1,' in v and '5045d0056413266e57c625dcd7c365b10e377c52' in v,'unexpected Lean executable')
    prefix=Path(tool(['lean','--print-prefix']))
    binaries={s:sha(prefix/'bin'/s) for s in ('lean','lake','leanchecker')}
    binaries['python3']=sha(Path(PY))
    return {'system':platform.system(),'release':platform.release(),'architecture':platform.machine(),
      'version':platform.mac_ver()[0],'python':platform.python_version(),'git':tool(['git','--version']),
      'lean':v,'lake':tool(['lake','--version']),'tools':binaries,'num_threads':os.environ.get('LEAN_NUM_THREADS'),
      'cargo':tool(['cargo','--version']) if shutil.which('cargo') else None,
      'rustc':tool(['rustc','--version']) if shutil.which('rustc') else None,
      'memory_units':'bytes' if platform.system()=='Darwin' else 'KiB'}

def fresh_dir(folder):
    folder.mkdir(parents=True,exist_ok=True)
    require(not any(folder.iterdir()),'expected empty report directory')

def digest_dir(folder,exclude=()):
    return {str(p.relative_to(folder)):sha(p) for p in sorted(folder.rglob('*')) if p.is_file()
            and str(p.relative_to(folder)) not in exclude}

class Session:
    def __init__(self,folder,tmp,mode):
        self.folder=folder.resolve()
        self.tmp=tmp.resolve()
        self.mode=mode
        self.id=secrets.token_hex(16)
        fresh_dir(self.folder)
        fresh_dir(self.tmp)
        self.start=utc()
        self.stages=[]
        self.environment=env_info()
        self.start_time=time.monotonic()
        self.snapshot('started')
        print('SESSION',self.id,self.mode,self.start,flush=True)
    def snapshot(self,result):
        output({'session':self.id,'mode':self.mode,'start':self.start,'updated':utc(),'result':result,
          'elapsed':round(time.monotonic()-self.start_time,3),'environment':self.environment,
          'roots_sha256':sha(BASE/'checker/roots.txt'),'stages':self.stages},self.folder/'run.json')
    def compact(self,s):
        for p,a in [(self.folder,'$REPORT'),(self.tmp,'$WORK'),(BASE,'$ROOT'),(Path.home(),'$HOME')]:
            s=s.replace(str(p),a)
        return s
    def step(self,stage,cmd,cwd=BASE,markers=(),extra=None):
        require(stage not in self.stages,'reused stage '+stage)
        log=self.folder/(stage+'.log')
        cmd=[str(x) for x in cmd]
        start=utc(); tick=time.monotonic()
        print('BEGIN',start,stage,flush=True)
        with log.open('xb') as f:
            p=subprocess.run(cmd,cwd=cwd,stdout=f,stderr=subprocess.STDOUT,
                    env={**os.environ,'TMPDIR':str(self.tmp),**(extra or {})})
        raw=log.read_bytes()
        normalized=self.compact(raw.decode('utf-8')).encode('utf-8')
        if raw!=normalized:
            (self.tmp/(stage+'.raw.log')).write_bytes(raw)
            log.write_bytes(normalized)
        record={'name':stage,'start':start,'end':utc(),'session':self.id,
           'cwd':self.compact(str(cwd)),'command':['$PYTHON3' if i==0 and t==PY else self.compact(t) for i,t in enumerate(cmd)],
           'paths_normalized':raw!=normalized,'raw_sha256':hashlib.sha256(raw).hexdigest(),
           'maxrss_children_so_far':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
           'elapsed':round(time.monotonic()-tick,3),'exit':p.returncode,'length':log.stat().st_size,
           'sha256':sha(log)}
        output(record,self.folder/(stage+'.json'))
        self.stages.append(stage)
        self.snapshot('in progress')
        if p.returncode:
            print(self.compact(log.read_text(errors='replace')[-2500:]),flush=True)
            raise Rejected('nonzero exit '+str(p.returncode)+' from '+stage)
        judge.evidence(record,self.id,self.stages)
        text=log.read_text(errors='replace')
        for marker in markers: require(marker in text,'missing output in '+stage+' for '+marker)
        print('PASS',stage,record['elapsed'],'s',flush=True)
        return text
    def preflight(self):
        roots()
        self.step('root-lock',[PY,'checks/protocol.py'],markers=['root inventory verified'])
        self.step('statement',[PY,'checks/compare.py','--controls'],markers=['control: mismatch','control: refused'])
        self.step('scan-controls',[PY,'checks/scan_sources.py','--self-test'],markers=['self test:'])
        self.step('scan',[PY,'checks/scan_sources.py'],markers=['no forbidden word'])
        self.step('axiom-controls',[PY,'checks/axiom_lists.py','--self-test'],markers=['self test:'])
    def project(self,build=True):
        self.step('external',[PY,'checks/external.py'],markers=['pinned source verification OK'])
        self.step('packages',[PY,'checks/sources.py','lean'],markers=['PIN mathlib '])
        if build:
            cache=(LEAN/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean')
            if not cache.exists():
                self.step('mathlib-cache',['lake','exe','cache','get'],LEAN)
            require(cache.exists(),'mathlib cache incomplete')
            self.step('build',['lake','build'],LEAN,['Build completed successfully'])
        self.step('external-after',[PY,'checks/external.py','--check'],markers=['pinned source verification OK'])
        self.step('packages-after',[PY,'checks/sources.py','lean','--check'],markers=['PIN mathlib '])
    def logic(self):
        s=self.step('signatures',['lake','env','lean','Signatures.lean'],LEAN,['depends on axioms'])
        judge.inspect_signatures(s)
        boundary=self.step('sharp',['lake','env','lean','Sharp.lean'],LEAN,['depends on axioms'])
        found=axiom_lists.lists(boundary)
        exact_names([n for n,_ in found],['Control1167.Boundary.'+n for n in ('jump','one_colour','weak_targets')],'boundary proofs')
        require(all(a<=ALLOWED for _,a in found),'unexpected boundary postulate')
        adversary=self.step('attacks',['lake','env','lean','Attacks.lean'],LEAN,['depends on axioms'])
        list_attacks=axiom_lists.lists(adversary)
        expected=['Puente.Cohen.genuinely_new']+['Control1167.Attacks.'+n for n in
           ('forgotten_order','wrong_cutoff','strict_cutoff','dense_not_immediate','colour_index')]
        expected+=['Erdos1167.'+n for n in ('default_needed','newF_not_holds','newF_forced')]
        exact_names([n for n,_ in list_attacks],expected,'semantic tests')
        require(all(a<=ALLOWED for _,a in list_attacks),'unexpected control postulate')
        for stage,f in [('check','Check.lean'),('controls','CheckControls.lean')]:
            s=self.step(stage,['lake','env','lean',f],LEAN,['depends on axioms'])
            issues=axiom_lists.errors((LEAN/f).read_text(),s)
            require(not issues,'; '.join(issues))
        self.step('audit',['lake','env','lean','AxiomAudit.lean'],LEAN,
            ['result: nothing was rejected','Control3 is an axiom','Control4 depends on the axiom Control3',
              'ControlBool depends on the axiom Lean.ofReduceBool','ControlNat depends on the axiom Lean.ofReduceNat'])
        self.step('dependencies',['lake','env','lean','Dependencies.lean'],LEAN,
            ['== result: nothing was rejected','Lean.reduceBool or Lean.reduceNat: false',
             'exceptions to (F0), (F1), (F2), (F3): 0 []'])
    def kernel(self):
        raw=self.tmp/'raw'
        raw.mkdir()
        self.step('fresh',['lake','env','lean','Fresh.lean'],LEAN,['FRESH OK'],{'CERTIFICATE_GRAPH':str(raw)})
        shutil.copyfile(self.folder/'fresh.log',raw/'fresh.log')
        graph=self.folder/'graph'
        self.step('graph-check',[PY,'checks/graph.py',raw,graph],markers=['GRAPH OK'])
        self.step('module-map',[PY,'checks/modules.py',graph],markers=['MAPPED'])
    def independent(self):
        for name in ['lean4lean','nanoda']:
            self.step('run-'+name,['bash','checker/'+name+'.sh',self.tmp/('build-'+name),self.folder],
                      markers=['strict:' if name=='lean4lean' else 'declarations checked; control passed'])
        self.step('agreement',[PY,'checks/judge.py',self.folder],markers=['RECONCILED'])
    def replay(self):
        self.step('leanchecker',[PY,'checks/replay.py'],markers=['LEANCHECKER OK'])
    def bridge(self):
        self.step('bridge-packages',[PY,'checks/sources.py','bridge'],markers=['PIN formal_conjectures '])
        self.step('pinned-comparison',[PY,'checks/compare.py',BRIDGE/'.lake/packages/formal_conjectures','--controls'],
            markers=['control: refused','control: mismatch'])
        self.step('bridge',['bash','run.sh'],BRIDGE,
            ['4.36.0','no sorryAx in the two theorems','Altered.lean fails in its last theorem'])
        self.step('bridge-after',[PY,'checks/sources.py','bridge','--check'],markers=['PIN formal_conjectures '])
    def end(self,required,result):
        exact_names(self.stages,required,'performed stages')
        judge.reports(self.folder,required,self.id)
        self.snapshot(result)
        output(digest_dir(self.folder,('reports.json',)),self.folder/'reports.json')
        print(result,self.id,flush=True)
