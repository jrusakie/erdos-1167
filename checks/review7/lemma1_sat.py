# Independent check of the combinatorial core of Lemma 1 (Claims A, B and well-definedness of the bijections).
# Two symbols a (arity n1), b (arity n2); x_t(a), x_r(b) are values; equality of values depends only on the relative
# position ("pattern") of the two index sets.  All constraints of an equivalence relation involve at most 3 index sets,
# so all of them are visible on 9 points; the instance is therefore equivalent to the infinite one.
import sys, itertools, time
from pysat.solvers import Cadical153
def pattern(t,r):
    pts=sorted(set(t)|set(r)); ix={p:i for i,p in enumerate(pts)}
    return (tuple(ix[p] for p in t),tuple(ix[p] for p in r))
def run(n1,n2,drop=None):
    ar={'a':n1,'b':n2}; var={}
    def V(s,t,u,r):
        k=(s,u)+pattern(t,r)
        if k not in var: var[k]=len(var)+1
        return var[k]
    clauses=set(); N=9
    kinds=['a','b']
    seen=set()
    for s,u,w in itertools.product(kinds,repeat=3):
        A=list(itertools.combinations(range(ar[s]+ar[u]+ar[w]),ar[s]))
        M=ar[s]+ar[u]+ar[w]
        for t in itertools.combinations(range(M),ar[s]):
            for r in itertools.combinations(range(M),ar[u]):
                for q in itertools.combinations(range(M),ar[w]):
                    un=set(t)|set(r)|set(q)
                    if un!=set(range(len(un))): continue
                    clauses.add((-V(s,t,u,r),-V(u,r,w,q),V(s,t,w,q)))
    for s in kinds:
        t=tuple(range(ar[s])); clauses.add((V(s,t,s,t),))
    for (s,u,p,q) in list(var):
        k2=(u,s,q,p)
        if k2 not in var: var[k2]=len(var)+1
        clauses.add((-var[(s,u,p,q)],var[k2]))
    # d-variables: i in d(s) iff values change when only the i-th element changes
    dv={}
    for s in kinds:
        for i in range(ar[s]):
            t=[2*j for j in range(ar[s])]; t2=list(t); t2[i]+=1
            dv[(s,i)]=-V(s,tuple(t),s,tuple(t2))
    base=[list(c) for c in clauses]
    out={}
    # Claim A: t[s]=t'[s] -> equal values.  Violation: a pattern of (s,t),(s,t') with same essential part but unequal
    def solve(viol):
        cl=[list(c) for c in base]; n=len(var); top=n; big=[]
        for lits in viol:
            top+=1; big.append(top)
            for l in lits: cl.append([-top,l])
        cl.append(big)
        with Cadical153(bootstrap_with=cl) as S: return S.solve()
    def ess(s,i,neg=False): return -dv[(s,i)] if neg else dv[(s,i)]
    violA=[]
    for (s,u,p,q),x in list(var.items()):
        if s!=u: continue
        lits=[-x]; ok=True
        for i in range(ar[s]):
            if p[i]!=q[i]: lits.append(ess(s,i,True))   # differing coordinate must be inessential
        violA.append(lits)
    out['A']=solve(violA)
    violB=[]
    for (s,u,p,q),x in list(var.items()):
        for i in range(ar[s]):
            # p[i] is in t[s] but not in r[u]
            if p[i] in q: violB.append([x,ess(s,i),ess(u,q.index(p[i]),True)])
            else: violB.append([x,ess(s,i)])
    out['B']=solve(violB) if violB else False
    # well-definedness: some pattern with equal values and same essential sets, another with same essential sets and unequal values
    violW=[]
    items=[(k,x) for k,x in var.items() if k[0]=='a' and k[1]=='b']
    def subsets(n): return [frozenset(c) for m in range(n+1) for c in itertools.combinations(range(n),m)]
    for da in subsets(n1):
        for db in subsets(n2):
            if len(da)!=len(db): continue
            fix=[ess('a',i,i not in da) for i in range(n1)]+[ess('b',i,i not in db) for i in range(n2)]
            same=[x for k,x in items if [k[2][i] for i in sorted(da)]==[k[3][i] for i in sorted(db)]]
            # chain is enough: neighbours in the list differ
            for x in same:
                for y in same:
                    if x!=y: violW.append(fix+[x,-y])
    out['W']=solve(violW) if violW else False
    # positive control: the constraints alone are satisfiable with a nontrivial d, and a wrong claim is refuted
    wrong=[]
    for (s,u,p,q),x in list(var.items()):
        if s=='a' and u=='b' and p!=q: wrong.append([x])
    out['control(sat expected)']=solve(wrong) if wrong else None
    return out,len(var),len(clauses)
if __name__=='__main__':
    n1,n2=int(sys.argv[1]),int(sys.argv[2]); t0=time.time()
    o,v,c=run(n1,n2); print((n1,n2),o,'vars',v,'clauses',c,'%.1fs'%(time.time()-t0),flush=True)
