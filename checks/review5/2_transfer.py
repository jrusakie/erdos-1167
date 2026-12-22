"""
Lemma 4.4(b) again, in the general situation: for u not a subset of X*, the set S(u) MAY MEET sets S*(u''), u'' subset of X*
(only S(u) subset of S*(u) for u subset of X* and disjointness inside each family are guaranteed by the definitions).
Coordinates are integers; g is a random total function; q,r are random finite pieces of g.
"""
import random, itertools
rng=random.Random(11)
def subs(T):
    T=sorted(T)
    for n in range(4):
        for u in itertools.combinations(T,n): yield u
def run():
    N=rng.randint(4,8); X=list(range(N)); Xs=sorted(rng.sample(X,rng.randint(2,N)))
    K=[rng.randint(0,2) for _ in range(4)]; Ks=[K[i]+rng.randint(0,3) for i in range(4)]
    cnt=itertools.count(); Sst={}; Sm={}
    for u in subs(Xs): Sst[u]=[next(cnt) for _ in range(Ks[len(u)])]; Sm[u]=Sst[u][:K[len(u)]]
    free=[x for u in Sst for x in Sst[u][K[len(u)]:]]; rng.shuffle(free)
    ov=0
    for u in subs(X):
        if u in Sm: continue
        L=[]
        for _ in range(K[len(u)]):
            if free and rng.random()<.7: L.append(free.pop()); ov+=1
            else: L.append(next(cnt))
        Sm[u]=L
    return N,X,Xs,K,Ks,Sm,Sst,ov,next(cnt)
def hat(F,e,T,p):
    out={}
    for u in subs(T):
        v=tuple(sorted(e[x] for x in u))
        for a,b in zip(F[u],F[v]):
            if a in p: out[b]=p[a]
    return out
tests=ovl=shared=0
trial=0
while tests<30000:
    trial+=1
    N,X,Xs,K,Ks,Sm,Sst,ov,M=run()
    y=rng.choice(Xs); Z=[z for z in Xs if z!=y and rng.random()<.4]; low=max([z for z in Z if z<y],default=-1)
    XyZ=[w for w in X if low<w<y]; Y=[w for w in Xs if low<w<y]
    if not XyZ or not Y: continue
    w0=rng.choice(XyZ)
    g=[rng.randint(0,1) for _ in range(M)]
    r={x:g[x] for u in subs(Z+[y]) for x in Sst[u] if rng.random()<.6}
    in0={x for u in subs(Z+[y]) for x in Sm[u]}
    r0={x:b for x,b in r.items() if x in in0}
    e0={z:z for z in Z}; e0[y]=w0
    er0=hat(Sm,e0,Z+[y],r0)
    if any(g[x]!=b for x,b in er0.items()): continue       # w0 is chosen with e^_{w0}(r0) in g
    q=dict(er0)
    for u in subs(Z+[w0,y]):
        for x in Sm[u]:
            if rng.random()<.6: q[x]=g[x]
    for w in Y:
        ew={z:z for z in Z}; ew[y]=w; fw={z:z for z in Z}; fw[y]=y; fw[w0]=w
        a=hat(Sm,fw,Z+[w0,y],q); b=hat(Sst,ew,Z+[y],r)
        assert all(b.get(x,v)==v for x,v in a.items()), "s_w is not a function"
        s=dict(a); s.update(b); tests+=1; ovl+= ov>0; shared+= any(x in b for x in a)
        for u in subs(Z+[y,w]):
            for x in Sst[u]:
                if x in s and w not in u: assert s[x]==g[x], "part without w is not contained in g"
        reg={x for u in subs(Z+[y,w]) for x in Sst[u]}
        assert set(s)<=reg
print("tests",tests,"with overlaps S(u) cap S*(u'')",ovl,"with common coordinates in both parts",shared,"failures 0")

# ---- negative control: w0 arbitrary and q any finite piece of g, i.e. the hypothesis  e^_{w0}(r0) c q  is dropped
fail=n=0
while n<20000:
    N,X,Xs,K,Ks,Sm,Sst,ov,M=run()
    y=rng.choice(Xs); Z=[z for z in Xs if z!=y and rng.random()<.4]; low=max([z for z in Z if z<y],default=-1)
    XyZ=[w for w in X if low<w<y]; Y=[w for w in Xs if low<w<y]
    if not XyZ or not Y: continue
    w0=rng.choice(XyZ); g=[rng.randint(0,1) for _ in range(M)]
    r={x:g[x] for u in subs(Z+[y]) for x in Sst[u] if rng.random()<.6}
    q={x:g[x] for u in subs(Z+[w0,y]) for x in Sm[u] if rng.random()<.6}
    w=rng.choice(Y)
    ew={z:z for z in Z}; ew[y]=w; fw={z:z for z in Z}; fw[y]=y; fw[w0]=w
    a=hat(Sm,fw,Z+[w0,y],q); b=hat(Sst,ew,Z+[y],r); n+=1
    fail+= any(b.get(x,v)!=v for x,v in a.items())
print("negative control (hypothesis dropped): inconsistent s_w in",fail,"of",n)
