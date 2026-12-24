"""Reconcile the driver output with the actual Lean4Lean environment."""
from pathlib import Path
import re,sys
from protocol import exact_names,require,roots,run,sha,ALLOWED

def check(report,inventory):
    expected=roots()
    s=report.read_text()
    exact_names(re.findall(r'^REPLAYED (\S+)$',s,re.M),expected,'Lean4Lean roots')
    m=re.findall(r'^constants (\d+): theorems (\d+), definitions (\d+), inductive types (\d+), constructors (\d+), recursors (\d+)$',s,re.M)
    k=re.findall(r'^checked (\d+) declarations in \d+ ms$',s,re.M)
    require(len(m)==len(k)==1,'missing or duplicate declaration count')
    total,thms,defs,ind,ctors,recs=map(int,m[0])
    names=inventory.read_text().splitlines()
    require(len(names)==len(set(names))==total and total>0,'incomplete inventory')
    require(set(expected)<=set(names),'root omitted from inventory')
    ax=re.findall(r'^axioms #\[([^\]]*)\]; unsafe or partial #\[\]; nested or mutual inductive types #\[\];',s,re.M)
    require(len(ax)==1 and set(ax[0].split(', '))<=ALLOWED,'unexpected postulates or exceptional declarations')
    # One addDecl for each simple inductive, automatically regenerated constructors and recursors.
    # This pinned replay performs one quotient addition per quotInfo declaration.
    require(int(k[0])==total-ctors-recs,'addDecl count does not match reconstructed environment')
    require('all are the identity: true' in s,'unchecked parameter erasure')
    print('VERIFIED INVENTORY',total,sha(inventory))

if __name__=='__main__': run(lambda:check(Path(sys.argv[1]),Path(sys.argv[2])))
