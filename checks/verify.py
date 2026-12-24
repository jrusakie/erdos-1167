"""End-to-end acceptance starts from the source inventory, never old project objects."""
import argparse, datetime, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
from protocol import BASE, require, run, sha, roots, output
from lock import code,verify,release
from stages import digest_dir
from judge import reports
from worker import PRE,DEPS,LOGIC,FRESH,DRIVERS,BRIDGE

def staging(base,stage,files):
    for name in [*files,'CODE.sha256']:
        out=stage/name
        out.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(base/name,out)
    verify(stage/'CODE.sha256',code(stage))
    flags={}
    for p,var in [('lean','E1167_PACKAGES'),('bridge','E1167_BRIDGE_PACKAGES')]:
        cache=Path(os.environ.get(var,base/p/'.lake/packages')).resolve()
        target=stage/p/'.lake/packages'
        if cache.exists():
            require(cache.is_dir(),'bad cache '+var)
            target.parent.mkdir(parents=True,exist_ok=True)
            target.symlink_to(cache,target_is_directory=True)
            flags[p]='pinned package sources and dependency build cache'
        else:
            require(var not in os.environ,'nonexistent supplied cache '+var)
            flags[p]='fresh Lake packages'
    return flags

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',nargs='?',default='accept',choices=('accept','quick'))
    full=parser.parse_args().mode=='accept'
    roots()
    lock=BASE/'CODE.sha256'
    files=code()
    if full:
        require(lock.is_file(),'missing CODE.sha256')
        verify(lock,files)
        release(BASE)
        manifest=sha(BASE/'SHA256SUMS')
    work=BASE/'.verify'
    work.mkdir(exist_ok=True)
    job=Path(tempfile.mkdtemp(prefix='job-',dir=work))
    folder=Path(os.environ.get('LOG_DIR',job/'report')).resolve()
    tmp=job/'work'
    tree=job/'sources' if full else BASE
    flags=staging(BASE,tree,files) if full else {}
    env=dict(os.environ,LEAN_NUM_THREADS='1',CARGO_BUILD_JOBS='2',PYTHONDONTWRITEBYTECODE='1')
    for key in ('LEAN_PATH','LEAN_SRC_PATH','L4L_INVENTORY','LEAN_SYSROOT','LEAN_TOOLCHAIN','ELAN_TOOLCHAIN','CERTIFICATE_GRAPH','LEAN_ABORT_ON_PANIC'):
        env.pop(key,None)
    if 'SOURCE_CACHE' in env: env['SOURCE_CACHE']=str(Path(env['SOURCE_CACHE']).resolve())
    for key in ('PYTHONPATH','PYTHONHOME'): env.pop(key,None)
    print('Clean staged sources' if full else 'PARTIAL CHECKS, local build',flush=True)
    print('Reports in',folder,flush=True)
    p=subprocess.run([sys.executable,'-B','checks/worker.py','clean' if full else 'quick',folder,tmp],cwd=tree,env=env)
    require(p.returncode==0,'worker failed with status '+str(p.returncode))
    r=json.loads((folder/'run.json').read_text())
    require(r['result']==('CLEAN CHECKS COMPLETE' if full else 'PARTIAL quick'),'incomplete worker report')
    recorded=json.loads((folder/'reports.json').read_text())
    require(recorded==digest_dir(folder,('reports.json',)),'missing or changed evidence')
    if not full:
        print('PARTIAL, no acceptance claim')
        return
    required=PRE+DEPS+LOGIC+FRESH+DRIVERS+BRIDGE+['build','mutants','leanchecker']
    reports(folder,required,r['session'])
    verify(tree/'CODE.sha256',code(tree))
    verify(lock,code())
    release(BASE)
    require(sha(BASE/'SHA256SUMS')==manifest,'release manifest changed during verification')
    require(sha(lock)==sha(tree/'CODE.sha256'),'input changed during verification')
    output({'status':'ACCEPTED','session':r['session'],'programs_sha256':sha(lock),
            'manifest_sha256':manifest,'reports_sha256':sha(folder/'reports.json'),'coverage_sha256':sha(folder/'coverage.json'),
            'started':r['start'],'finished':r['updated'],'cache':flags,
            'roots':roots(),'toolchain':r['environment']},folder/'acceptance.json')
    print('ACCEPTED',r['session'],len(roots()),'roots, including the five required claims',flush=True)
if __name__=='__main__': run(main)
