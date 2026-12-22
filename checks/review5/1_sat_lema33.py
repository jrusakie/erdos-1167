"""
Mechanical check of Claim A, Claim B and of the well-definedness/bijectivity of pi* (Lemma 3.3).

Abstract setting: a relation  (t,i) ~ (r,j)  <=>  x_t(i) = x_r(j),  t,r finite subsets (size<=3) of a linear order,
i in I_|t|, j in I_|r|.  The only facts used by the paper are
   * ~ is an equivalence relation,
   * ~ is pattern invariant (3.3).
We take TWO abstract indices for every size n (the claims never talk about more than two indices at the same time,
so a counterexample with bigger I_n restricts to one of these), and ask a SAT solver for a counterexample.
Transitivity is imposed on ALL triples (t,r,s) of sets of size <=3 up to order isomorphism (union of size <=9).
"""
import itertools, sys, time
from pysat.solvers import Cadical153, Glucose4

SIZES = [0,1,2,3]
IDX = [0,1]
var = {}
def norm(t, r):
    u = sorted(set(t)|set(r)); pos = {x:k for k,x in enumerate(u)}
    return (tuple(pos[x] for x in t), tuple(pos[x] for x in r))
def V(t,i,r,j):
    a,b = norm(t,r)
    # symmetric relation: choose a canonical representative of {((t,i),(r,j)),((r,j),(t,i))}
    k1 = (a,i,b,j); k2 = (b,j,a,i)
    k = min(k1,k2)
    if k not in var: var[k] = len(var)+1
    return var[k]

def patterns(nsets):
    """all tuples of nsets subsets of {0..m-1}, each of size<=3, whose union is {0..m-1}, m>=0"""
    out = []
    memb = [c for c in range(1, 2**nsets)]
    def rec(cur, cnt):
        out.append([tuple(k for k,c in enumerate(cur) if c>>s & 1) for s in range(nsets)])
        for c in memb:
            nc = [cnt[s] + (c>>s & 1) for s in range(nsets)]
            if max(nc) <= 3:
                rec(cur+[c], nc)
    rec([], [0]*nsets)
    return out

t0 = time.time()
P2 = patterns(2)
P3 = patterns(3)
print("pair patterns", len(P2), " triple patterns", len(P3))
s = Cadical153()
ncl = 0
for t in [(),(0,),(0,1),(0,1,2)]:
    for i in IDX:
        s.add_clause([V(t,i,t,i)]); ncl += 1
for (t,r,q) in P3:
    for i in IDX:
        for j in IDX:
            for k in IDX:
                a,b,c = V(t,i,r,j), V(r,j,q,k), V(t,i,q,k)
                s.add_clause([-a,-b,c]); ncl += 1
print("vars", len(var), "clauses", ncl, "t=%.1fs"%(time.time()-t0))
assert s.solve()      # the theory itself is consistent
def chg(n,i):         # variable:  x_t(idx)=x_t'(idx) if t,t' differ exactly in the i-th element (0-based)
    t  = tuple(2*k for k in range(n))
    t2 = tuple(2*k+(1 if k==i else 0) for k in range(n))
    return t, t2
def D(n,i,idx):       # literal that is TRUE iff i in d_n(idx)
    a,b = chg(n,i)
    return -V(a,idx,b,idx)

# ---- both orders of change give the same variable (inequality "for one pair" => "for all")
for n in (1,2,3):
    for i in range(n):
        a,b = chg(n,i)
        for idx in IDX: assert V(a,idx,b,idx)==V(b,idx,a,idx)

# ---- Claim A
bad = 0; calls = 0
for (t,r) in P2:
    if len(t)!=len(r): continue
    n = len(t)
    for idx in IDX:
        ass = [-D(n,i,idx) for i in range(n) if t[i]!=r[i]] + [-V(t,idx,r,idx)]
        calls += 1
        if s.solve(assumptions=ass): bad += 1; print("Claim A fails", t, r, idx)
print("Claim A: calls", calls, "counterexamples", bad)

# ---- Claim B   (t[i]=r[j] as SETS)
bad = 0; calls = 0
for (t,r) in P2:
    n,m = len(t),len(r)
    for i in IDX:
        for j in IDX:
            base = [V(t,i,r,j)]
            for a in range(n):       # z=t_a in t[i] \ r[j]
                ass = base + [D(n,a,i)]
                if t[a] in r: ass.append(-D(m, r.index(t[a]), j))
                calls += 1
                if s.solve(assumptions=ass): bad += 1; print("Claim B fails", t,r,i,j,a)
print("Claim B: calls", calls, "counterexamples", bad)

# ---- pi* well defined: value of x_t(i)=x_r(j) for t[i]=r[j]=u does not depend on the choice of t,r,u
bad = 0; calls = 0
act = len(var)+1000
for n in SIZES:
    for m in SIZES:
        pats = [(t,r) for (t,r) in P2 if len(t)==n and len(r)==m]
        for i in IDX:
            for j in IDX:
                for d in itertools.chain.from_iterable(itertools.combinations(range(n),k) for k in range(n+1)):
                    for e in itertools.combinations(range(m), len(d)):
                        good = [(t,r) for (t,r) in pats if tuple(t[a] for a in d)==tuple(r[b] for b in e)]
                        if len(good)<2: continue
                        act += 1
                        s.add_clause([-act]+[ V(t,i,r,j) for (t,r) in good])
                        s.add_clause([-act]+[-V(t,i,r,j) for (t,r) in good])
                        ass = [act]+[ D(n,a,i) if a in d else -D(n,a,i) for a in range(n)] \
                                   +[ D(m,b,j) if b in e else -D(m,b,j) for b in range(m)]
                        calls += 1
                        if s.solve(assumptions=ass): bad += 1; print("pi* fails", n,m,i,j,d,e)
print("pi* well defined / injective: calls", calls, "counterexamples", bad)

# ---- sanity: the solver is able to realise every combination of essential coordinates (no vacuity)
ok = 0; tot = 0
for n in (1,2,3):
    for d in itertools.chain.from_iterable(itertools.combinations(range(n),k) for k in range(n+1)):
        tot += 1
        if s.solve(assumptions=[ D(n,a,0) if a in d else -D(n,a,0) for a in range(n)]): ok += 1
print("non-vacuity: realisable sets d_n(i):", ok, "of", tot, " total time %.1fs"%(time.time()-t0))
