#!/usr/bin/env python3
"""Check the archived clean run. This inspector never issues proof acceptance."""
import argparse, hashlib, json
from pathlib import Path
BASE=Path(__file__).resolve().parents[1]
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    return json.loads(p.read_bytes())
def need(a,m):
    if not a:raise ValueError(m)
def verify(folder):
    core=BASE/'evidence/core'
    a=load(folder/'acceptance.json')
    r=load(folder/'run.json')
    need(a['status']=='ACCEPTED' and r['result']=='CLEAN CHECKS COMPLETE' and r['mode']=='clean','run type')
    need(a['session']==r['session'] and a['started']==r['start'] and a['finished']==r['updated'],'mixed sessions')
    need(a['programs_sha256']==sha(BASE/'CODE.sha256') and a['manifest_sha256']==sha(core/'INPUT.sha256'),'core identity')
    need(a['reports_sha256']==sha(folder/'reports.json') and a['coverage_sha256']==sha(folder/'coverage.json'),'report identity')
    lines=(core/'INPUT.sha256').read_text().splitlines()
    need(len(lines)==504,'archived input count')
    inputs=(BASE/'CODE.sha256').read_text().splitlines()
    need(len(inputs)==501 and len(set(inputs))==501 and set(inputs)<=set(lines),'input inventory')
    need(sha(core/'NOTICE')==sha(BASE/'NOTICE'),'notice')
    for line in lines:
        d,name=line.split('  ',1)
        p=core/'NOTICE' if name=='NOTICE' else BASE/name
        need(p.resolve().is_relative_to(BASE) and d==sha(p),'changed input '+name)
    cov=load(folder/'coverage.json')
    roots=(BASE/'checker/roots.txt').read_text().splitlines()
    need(roots==a['roots']==cov['root_names'] and len(roots)==len(set(roots))==cov['roots']==245,'roots')
    raw=load(folder/'reports.json')
    need(len(raw)==84,'record count')
    need({p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}==
         set(raw)|{'reports.json','acceptance.json'},'file set')
    for n,d in raw.items():need(sha(folder/n)==d,'distributed hash '+n)
    need(len(set(r['stages']))==len(r['stages'])==29,'stage count')
    symbolic=0
    for stage in r['stages']:
        meta=load(folder/(stage+'.json'))
        need(meta['name']==stage and meta['session']==a['session'] and meta['exit']==0,'stage '+stage)
        symbolic+=int(meta['command'][0]=='$PYTHON3')
        log=folder/(stage+'.log')
        need(sha(log)==meta['sha256'] and 0<log.stat().st_size==meta['length'],'stage output '+stage)
    print('Archived clean run matches the distributed evidence')
    print(len(r['stages']), 'stages,',len(roots),'roots,',len(raw),'unchanged records')
    print(symbolic,'stage command paths recorded as $PYTHON3 before hashing')
    print('Use bash verify.sh for a fresh run.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--logs',type=Path,default=BASE/'logs')
    verify(p.parse_args().logs)
