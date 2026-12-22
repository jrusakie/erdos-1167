"""
Finite brute force for the ZFC colourings used in the 'proves too much' tests (letters as in informe.md, section 5).
It checks the finite part only: "no homogeneous 4-set (5-set) in a colour != 0", and the shape of the other homogeneous sets.
Points are leaves of a binary tree; `outlier` = the point that splits first (level low), the other two split at level high.
"""
import itertools, random
rng=random.Random(3)
def leaves(L): return list(itertools.product((0,1),repeat=L))
def dl(a,b):
    for i,(x,y) in enumerate(zip(a,b)):
        if x!=y: return i
def split3(a,b,c):
    ab,ac,bc=dl(a,b),dl(a,c),dl(b,c)
    if ab==ac: return a,(b,c),ab,bc
    if ab==bc: return b,(a,c),ab,ac
    return c,(a,b),ac,ab
def tf(L,cols,zero):                      # random colouring of pairs without homogeneous triple in cols
    while True:
        e={p:rng.choice(([0] if zero else [])+cols) for p in itertools.combinations(range(L),2)}
        if all(not(e[a,b]==e[a,c]==e[b,c]!=0) for a,b,c in itertools.combinations(range(L),3)): return e
def hom4(L,c):
    n=bad=0
    for Q in itertools.combinations(leaves(L),4):
        cs={c(*t) for t in itertools.combinations(Q,3)}; n+=1
        bad+= len(cs)==1 and 0 not in cs
    return n,bad
# (a) chi<=2^theta: colour (d(block(low),block(high)), side of the outlier), 0 if same block; d has no homogeneous triple
def test_a(L,blk,nb):
    d=tf(nb,[1,2],False)
    def c(a,b,x):
        o,_,lo,hi=split3(a,b,x); u,v=blk(lo),blk(hi)
        return 0 if u==v else (d[u,v],o[lo])
    return hom4(L,c)
print("(a) 4-sets, homogeneous in colour!=0:",test_a(6,lambda i:i//2,3),test_a(5,lambda i:i,5))
# (b) two infinite targets: colour 1 if the outlier is not the least point, else e(low,high)
def test_b(L,reps):
    n=bad=one=inc=0
    for _ in range(reps):
        e=tf(L,[2,3],True)
        for Q in itertools.combinations(leaves(L),4):
            for x in itertools.permutations(Q):
                n+=1; cs=set()
                for i,j,k in itertools.combinations(range(4),3):
                    o,_,lo,hi=split3(x[i],x[j],x[k]); cs.add(1 if o!=x[i] else e[lo,hi])
                    if len(cs)>1: break
                if len(cs)==1:
                    v=cs.pop(); bad+= v>=2
                    if v==1: one+=1; inc+= dl(x[0],x[1])<dl(x[0],x[2])<dl(x[0],x[3])
    return n,bad,one,inc
print("(b) ordered 4-sets, hom. in colour>=2, hom. in colour 1, of these with increasing levels d(x0,x1)<d(x0,x2)<d(x0,x3):",test_b(4,8))
# (c) lambda^+: colour 1 iff the outlier is the largest point, goes left, and x' goes right of x (x<x' close pair)
def test_c(L):
    n=bad=trip=0
    def P(a,b,c):
        o,_,lo,hi=split3(a,b,c); return o==c and c[lo]==0 and b[hi]==1
    for Q in itertools.combinations(leaves(L),4):
        for x in itertools.permutations(Q):
            r=[P(x[i],x[j],x[k]) for i,j,k in itertools.combinations(range(4),3)]; n+=1; bad+=all(r); trip+=any(r)
    return n,bad,trip
print("(c) ordered 4-sets, homogeneous in colour 1, containing a triple of colour 1:",test_c(4))
# (d) lambda regular: non-monotone triples get two colours of their own; monotone ones (e(min,max),K-type,zeta) if e!=0
def test_d(L,reps):
    n=bad=zero=viol=0
    for _ in range(reps):
        e=tf(L,[1,2],True)
        def col(x,y,z):
            k=(x<y,y<z)
            if k[0]!=k[1]: return ("K",k)
            a,b=dl(x,y),dl(y,z); v=e[min(a,b),max(a,b)]
            return (v,k[0],a<b) if v else 0
        for Q in itertools.combinations(leaves(L),4):
            for x in itertools.permutations(Q):
                n+=1; cs={col(x[i],x[j],x[k]) for i,j,k in itertools.combinations(range(4),3)}
                if len(cs)==1:
                    if 0 in cs: zero+=1; viol+= len({x[i]<x[i+1] for i in range(3)})!=1
                    else: bad+=1
    return n,bad,zero,viol
print("(d) ordered 4-sets, hom. in colour!=0, 0-homogeneous, of these not monotone:",test_d(4,10))
# (e) exponent 4, target 5: type 2+2 -> (A,eA(levels of the two pairs)); type 1+3 -> (B,eB(mid,high)); 0 if equal levels or e=0
def test_e(L,reps):
    n=bad=0
    for _ in range(reps):
        eA,eB=tf(L,[1,2],True),tf(L,[1,2],True)
        def c(Q):
            lo=min(dl(a,b) for a,b in itertools.combinations(Q,2))
            s0=[q for q in Q if q[lo]==0]; s1=[q for q in Q if q[lo]==1]
            if len(s0)==2:
                a,b=dl(*s0),dl(*s1)
                if a==b: return 0
                v=eA[min(a,b),max(a,b)]; return ("A",v) if v else 0
            _,_,mid,hi=split3(*(s0 if len(s0)==3 else s1)); v=eB[mid,hi]; return ("B",v) if v else 0
        for R in itertools.combinations(leaves(L),5):
            n+=1; cs={c(Q) for Q in itertools.combinations(R,4)}
            bad+= len(cs)==1 and 0 not in cs
    return n,bad
print("(e) 5-sets, homogeneous in colour!=0:",test_e(4,40),test_e(5,1))
# (g) lambda colours: colour (low,high,side of the outlier): no homogeneous 4-set at all
def cg(a,b,x):
    o,_,lo,hi=split3(a,b,x); return (lo,hi,o[lo])
print("(g) 4-sets, homogeneous:",hom4(5,cg))
