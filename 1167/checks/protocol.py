"""Common checks for the verification entry points. No assertions disabled by -O."""
from pathlib import Path
import hashlib, json, os, re, sys

BASE=Path(__file__).resolve().parents[1]
CERT='Erdos1167.Certificate.'
PRINCIPAL=tuple(CERT+x for x in ('independence_of_zfc','joint_relative_consistency',
    'positive_relative_consistency','negative_relative_consistency','positive_nonrefutability'))
CLOSED=PRINCIPAL+tuple(CERT+x for x in (
    'Finite.independence',
    'Finite.joint',
    'Finite.negative',
    'Finite.no_gch',
    'Finite.retained',
    'Finite.not_forced',
    'Local.negative',
    'Local.joint',
    'Local.independence'))
ALLOWED={'Classical.choice','propext','Quot.sound'}
ROOT_HASH='aa554a914b99301b60072b9ab4b383b18f83adb7a7b44af8d74c57a697cd17c1'

class Rejected(Exception): pass

def require(test, message):
    if not test: raise Rejected(message)

def sha(path):
    with open(path,'rb') as f:
        h=hashlib.sha256()
        for b in iter(lambda: f.read(1<<20),b''): h.update(b)
        return h.hexdigest()

def roots(path=BASE/'checker/roots.txt'):
    r=path.read_text().splitlines()
    for n in CLOSED: require(r.count(n)==1,'missing or duplicate required root '+n)
    require(len(r)==len(set(r)) and all(re.fullmatch(r"[\w.']+",s) for s in r),'invalid root inventory')
    require(sha(path)==ROOT_HASH,'root inventory digest changed')
    return r

def exact_names(found,expected,what):
    found=list(found)
    require(len(found)==len(set(found)),what+': duplicate entry')
    a=set(found); b=set(expected)
    if a!=b: raise Rejected(f'{what}: missing {sorted(b-a)[:8]}, unexpected {sorted(a-b)[:8]}')

def output(data,path):
    path.write_text(json.dumps(data,ensure_ascii=False,indent=2,sort_keys=True)+'\n')

def run(main):
    try: main()
    except Rejected as e: raise SystemExit('REJECTED: '+str(e))

if __name__=='__main__':
    run(lambda: print('root inventory verified',len(roots()),ROOT_HASH))
