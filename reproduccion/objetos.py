#!/usr/bin/env python3
"""Explain module object digest differences for two local clean builds.
Read-only. This narrow test applies when absolute job root paths have equal byte length.
Usage: python3 -B objetos.py JOB_A JOB_B REPORT_A REPORT_B > objetos.tsv
Use .verify/job-... roots and their report directories, not individual .olean paths.
No binary or local path is copied to the output.
"""
import csv,hashlib,sys
from pathlib import Path
def h(b):
    return hashlib.sha256(b).hexdigest()
def exact(ok,why):
    if not ok: raise ValueError(why)
def table(folder):
    with (folder/'graph/modules.tsv').open(encoding='utf-8',newline='') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    return rows
def audit(a,b,f,g):
    a,b=a.resolve(),b.resolve()
    rows=table(f)
    other=table(g)
    exact(a!=b and len(bytes(a))==len(bytes(b)),'Need two distinct equal-length job paths')
    yield ['module','source','source_sha256','first_olean_sha256','second_olean_sha256','bytes',
           'source_path_offset_zero_based','absolute_path_bytes','different_bytes','both_after_equal_length_mask_sha256']
    for x,y in zip(rows,other,strict=True):
        m=x['module']
        exact({k:v for k,v in x.items() if k!='olean_sha256'}==
              {k:v for k,v in y.items() if k!='olean_sha256'},'other module difference '+m)
        if x['olean_sha256']==y['olean_sha256']:continue
        exact(x['provider']=='project','different external object '+m)
        outputs=[]
        for t,z in ((a,x),(b,y)):
            home=t/'sources/lean'
            s=home/x['source']
            o=home/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.olean')
            exact(s.resolve().is_relative_to(home) and o.resolve().is_relative_to(home),'path '+m)
            raw=o.read_bytes()
            exact(h(raw)==z['olean_sha256'] and h(s.read_bytes())==z['source_sha256'],'file digest '+m)
            absolute=bytes(s)
            exact(raw.count(absolute+b'\0')==1 and raw.count(bytes(t))==1,'embedded source path '+m)
            pos=raw.index(absolute)
            masked=raw[:pos]+b'?'*len(absolute)+raw[pos+len(absolute):]
            outputs.append((raw,absolute,pos,masked))
        (c,u,i,w),(d,v,j,z)=outputs
        exact(i==j and len(u)==len(v) and w==z,'different bytes outside the file name '+m)
        exact(c.replace(u,v)==d and d.replace(v,u)==c,'two-way byte comparison '+m)
        yield [m,x['source'],x['source_sha256'],h(c),h(d),len(c),i,len(u),sum(t!=s for t,s in zip(u,v)),h(w)]
if __name__=='__main__':
    writer=csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
    writer.writerows(audit(*(Path(s) for s in sys.argv[1:])))
