#!/usr/bin/env python3
"""Check the archived first run, never issue a new proof acceptance."""
import argparse, csv, hashlib, json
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
    for line in (core/'INPUT.sha256').read_text().splitlines():
        d,name=line.split('  ',1)
        p=core/'NOTICE' if name=='NOTICE' else BASE/name
        need(p.resolve().is_relative_to(BASE) and d==sha(p),'changed input '+name)
    cov=load(folder/'coverage.json')
    roots=(BASE/'checker/roots.txt').read_text().splitlines()
    need(roots==a['roots']==cov['root_names'] and len(roots)==len(set(roots))==cov['roots']==128,'roots')
    raw=load(folder/'reports.json')
    changes=list(csv.DictReader((core/'normalization.tsv').open(),delimiter='\t'))
    need(len(raw)==84 and len(changes)==17,'count')
    norm={}
    for e in changes:
        path=e['metadata']
        need(path in raw and e['as_run']==raw[path] and path not in norm,'unknown original')
        need(e['field']=='command[0]' and load(folder/path)['command'][0]==e['replacement']=='$PYTHON3','normalization')
        norm[path]=e['distributed']
    need({p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}==
         set(raw)|{'reports.json','acceptance.json'},'file set')
    for n,d in raw.items():need(sha(folder/n)==norm.get(n,d),'distributed hash '+n)
    need(len(set(r['stages']))==len(r['stages'])==29,'stage count')
    for stage in r['stages']:
        meta=load(folder/(stage+'.json'))
        need(meta['name']==stage and meta['session']==a['session'] and meta['exit']==0,'stage '+stage)
        log=folder/(stage+'.log')
        need(sha(log)==meta['sha256'] and 0<log.stat().st_size==meta['length'],'stage output '+stage)
    print('Archived first run matches the distributed evidence')
    print('29 stages, 128 roots, 67 unmodified records, 17 public command paths')
    print('The private original argv[0] values cannot be recovered or rechecked here.')
    print('Use bash verify.sh for a fresh run.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--logs',type=Path,default=BASE/'logs')
    verify(p.parse_args().logs)
