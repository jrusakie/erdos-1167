"""Only the fresh full run can produce an acceptance report."""
import os, sys
from pathlib import Path
from protocol import BASE, run, require, sha, output
from stages import Session, PY

PRE=['root-lock','statement','scan-controls','scan','axiom-controls']
DEPS=['external','packages','external-after','packages-after']
LOGIC=['signatures','sharp','attacks','check','controls','audit','dependencies']
FRESH=['fresh','graph-check','module-map']
DRIVERS=['run-lean4lean','run-nanoda','agreement']
BRIDGE=['bridge-packages','pinned-comparison','bridge','bridge-after']

def main():
    mode,folder,tmp=sys.argv[1:]
    require(mode in ['pilot','quick','clean'],'unknown verification mode')
    full=mode=='clean'
    if full:
        require(not (BASE/'lean/.lake/build').exists() and not (BASE/'bridge/.lake/build').exists()
              and not (BASE/'external').exists(),'nonempty build folder')
    s=Session(Path(folder),Path(tmp),mode)
    try:
        s.preflight()
        s.project(mode!='pilot')
        s.logic()
        s.kernel()
        if mode!='quick':
            s.independent()
            s.step('mutants',[PY,'checks/mutations.py',s.folder/'mutations',s.tmp/'mutations'],markers=['MUTATION PLAN OK'])
        if full:
            s.replay()
            s.bridge()
        wanted=PRE+DEPS+LOGIC+FRESH
        if mode!='pilot': wanted+=['build']
        if 'mathlib-cache' in s.stages: wanted+=['mathlib-cache']
        if mode!='quick': wanted+=[*DRIVERS,'mutants']
        if full: wanted+=['leanchecker',*BRIDGE]
        s.end(wanted,'CLEAN CHECKS COMPLETE' if full else 'PARTIAL '+mode)
    except BaseException:
        s.snapshot('failed')
        raise
if __name__=='__main__': run(main)
