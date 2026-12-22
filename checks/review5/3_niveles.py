"""
Concrete test of the level calculus of sections 5-6 on tree colourings.
Points = 0/1 sequences (Cohen functions) + a place in a dense order.  C = {W,2W,...}: c_v=(v+1)W, v(d)=min{v: d<c_v}=d//W.
For a triple with outlier o (splits first, at `low`) and close pair p<p' (splits at `high`):
     c = 0                                  if v(low)=v(high)
     c = e[pi](v(low),v(high))              otherwise,
     pi = (rank of o in the ordinal order, bit of o at low, bit of p at high):  12 INDEPENDENT random functions e[pi].
"typical near y at level v w.r.t. Z":  w<y, w above all z in Z below y, w agrees with y up to a level d >= c_v that is above all
     delta(z,y), z in Z, and w(d)=D (the typical direction, a fixed bit), y(d)=1-D; shrinking = next point of C is above d.
Predictions of the paper (computed from the definitions):
     E(z;y)(v) = e[pi](v(delta(z,y)),v+1) if v>=v(delta(z,y)), 0 otherwise
     a^<_b(v)  = e[(0,D,D)](b+1,v+1), a^>_b(v)=e[(2,1-D,D)](b+1,v+1)  for v>b,  and 0 for v<=b
"""
import random, itertools
from fractions import Fraction as Fr
M=9; W=80; L=(M+1)*W
class Pt:
    __slots__=("s","o","name")
    def __init__(self,s,o,name): self.s=s; self.o=o; self.name=name
def delta(p,q):
    for i in range(L):
        if p.s[i]!=q.s[i]: return i
    raise ValueError("equal")
def lev(d): return d//W
def colour(e,a,b,c):
    a,b,c=sorted((a,b,c),key=lambda p:p.o)
    dab,dac,dbc=delta(a,b),delta(a,c),delta(b,c)
    if dab==dac: o,(p,q),low,high,rk=a,(b,c),dab,dbc,0
    elif dab==dbc: o,(p,q),low,high,rk=b,(a,c),dab,dac,1
    else:
        assert dac==dbc; o,(p,q),low,high,rk=c,(a,b),dac,dab,2
    assert low<high
    vl,vh=lev(low),lev(high)
    if vl==vh: return 0
    return e[(rk,o.s[low],p.s[high])][vl][vh]
def typical(rng,y,Z,v,D,name):
    """typical point near y at level v (alpha=c_v) w.r.t. Z; None if the finite interval is exhausted"""
    lo=max([(v+1)*W]+[delta(z,y)+1 for z in Z])
    cand=[d for d in range(lo,(v+2)*W) if y.s[d]==1-D]
    if not cand: return None
    d=cand[0] if rng.random()<.7 else cand[min(len(cand)-1,rng.randint(0,2))]
    s=y.s[:d]+[D]+[rng.randint(0,1) for _ in range(L-d-1)]
    below=max([z.o for z in Z if z.o<y.o],default=y.o-1)
    return Pt(s,(below+y.o)/2,name)
rng=random.Random(7)
PIS=[(rk,x,z) for rk in range(3) for x in (0,1) for z in (0,1)]
def rand_e(p0,K):
    return {pi:[[0 if rng.random()<p0 else rng.randint(1,K) for _ in range(M+1)] for _ in range(M+1)] for pi in PIS}
def aless(e,D,b,v): return e[(0,D,D)][b+1][v+1] if v>b else 0
def agr(e,D,b,v): return e[(2,1-D,D)][b+1][v+1] if v>b else 0
# ---------- final homogeneous set (6.2-6.4)
tot=0; trip=0; badtr=0; control_nonzero=0; control=0
for trial in range(400):
    D=rng.randint(0,1); e=rand_e(rng.choice([.3,.5,.7]),4)
    b=rng.randint(0,2)
    T=[v for v in range(M) if aless(e,D,b,v)==0 and agr(e,D,b,v)==0]
    vs=[v for v in T if v>b]
    if len(vs)<3: continue
    J=min(len(vs),4); vs=sorted(rng.sample(vs,J))
    y=Pt([rng.randint(0,1) for _ in range(L)],Fr(0),"y")
    sj=[]
    for j in range(J):
        w=typical(rng,y,sj,b,D,f"s{j}")
        if w is None: break
        sj.append(w)
    if len(sj)<J: continue
    allz=sj+[y]; H=[]; ok=True
    for j in range(J):
        Z=[z for z in allz if z is not sj[j]]
        # H(j, alpha_j) is chosen w.r.t. everything built at earlier levels, but it does not know later clusters
        cl=[]
        for i in range(4):
            x=typical(rng,sj[j],Z+cl,vs[j],D,f"x{j},{i}")
            if x is None: ok=False;break
            cl.append(x)
        if not ok: break
        H.append(cl); allz=allz+cl
    if not ok: continue
    tot+=1
    pts=[x for cl in H for x in cl]+[y]
    assert [p.name for p in sorted(pts,key=lambda p:p.o)]==[p.name for p in pts], "order type wrong"
    for t in itertools.combinations(pts,3):
        trip+=1
        if colour(e,*t)!=0: badtr+=1; print("BAD",[p.name for p in t],colour(e,*t))
    # negative control: put a cluster at a level outside T_b -> nonzero colours must appear
    out=[v for v in range(b+1,M) if v not in T]
    if out:
        v=rng.choice(out); Z=[z for z in sj+[y] if z is not sj[1]]; cl=[]
        for i in range(2):
            x=typical(rng,sj[1],Z+cl,v,D,"c%d"%i); 
            if x is None: break
            cl.append(x)
        if len(cl)==2:
            control+=1
            control_nonzero += any(colour(e,z,cl[0],cl[1])!=0 for z in Z)
print("final set: runs",tot,"triples",trip,"nonzero",badtr,"| control runs",control,"with nonzero colour",control_nonzero)
# ---------- Lemma 6.1, both cases, and E(z;y) prediction
n1=n2=bad=0; Echeck=0
for trial in range(4000):
    D=rng.randint(0,1); e=rand_e(.0,2)
    trs=list(itertools.combinations(range(M-1),3)); rng.shuffle(trs)
    y=Pt([rng.randint(0,1) for _ in range(L)],Fr(0),"y")
    for (b1,b2,b3) in trs:
        eps={aless(e,D,b1,b2),aless(e,D,b1,b3),aless(e,D,b2,b3)}
        if len(eps)==1 and 0 not in eps:
            x1=typical(rng,y,[],b1,D,"x1"); x2=x1 and typical(rng,y,[x1],b2,D,"x2"); x3=x2 and typical(rng,y,[x1,x2],b3,D,"x3")
            if not x3: break
            cols={colour(e,*t) for t in itertools.combinations([x1,x2,x3,y],3)}; n1+=1
            if cols!=eps: bad+=1; print("case eps fails",cols,eps)
            break
    for (b1,b2,b3) in trs:
        eps={agr(e,D,b1,b2),agr(e,D,b1,b3),agr(e,D,b2,b3)}
        if len(eps)==1 and 0 not in eps:
            y2=typical(rng,y,[],b1,D,"y2"); y1=y2 and typical(rng,y2,[y],b2,D,"y1"); y0=y1 and typical(rng,y1,[y,y2],b3,D,"y0")
            if not y0: break
            cols={colour(e,*t) for t in itertools.combinations([y0,y1,y2,y],3)}; n2+=1
            if cols!=eps: bad+=1; print("case eps' fails",cols,eps)
            break
    # E(z;y)(v) computed by a really chosen typical w versus the formula
    z=typical(rng,y,[],rng.randint(0,4),D,"z")
    if z:
        for (zz,yy) in ((z,y),(y,z)):
            u=lev(delta(zz,yy))
            for v in range(u,M-1):
                w=typical(rng,yy,[zz],v,D,"w")
                if w:
                    rk=0 if zz.o<yy.o else 2
                    pred=e[(rk,zz.s[delta(zz,yy)],D)][u][v+1] if v>=u else 0
                    Echeck+=1
                    if colour(e,zz,w,yy)!=pred: bad+=1; print("E fails")
print("Lemma 6.1: case eps runs",n1," case eps' runs",n2," E(z;y) checks",Echeck," failures",bad)
