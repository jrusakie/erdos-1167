# Independent mechanical check of Lemma 3 and of the final Claim (A5), using ONLY the clauses of "typical".
# Terms:  ('c',{a,b,c}) value of the colouring;  ('E',z,y) an element of R;  ('Ev',z,y,v) its value at level v;
#         ('L',b,y),('R',b,y) elements of R;  constants ('l',b),('r',b);  values ('lv',b,v),('rv',b,v).
import itertools
class UF:
    def __init__(s): s.p={}
    def f(s,x):
        s.p.setdefault(x,x)
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b):
        a,b=s.f(a),s.f(b)
        if a!=b: s.p[a]=b
class Model:
    """rank[p] = largest k with p in X_k ; limits: X_{k+1} subset Lim_k, y itself in Lim_2"""
    def __init__(s,levels,skip=()):
        s.uf=UF(); s.rank={}; s.lim={}; s.order=[]; s.eqR=[]; s.levels=levels; s.skip=set(skip); s.bs=set(levels)
    def add(s,p,rank,lim): s.rank[p]=rank; s.lim[p]=lim
    def c(s,*t): assert len(set(t))==3; return ('c',frozenset(t))
    def eqfun(s,A,B): s.eqR.append((A,B))          # equality of elements of R
    def typical(s,w,k,ys,Z,v,const=None):
        assert s.lim[ys]>=k, ('limit',ys,k)
        assert all(s.rank[z]>=k and z!=ys and z!=w for z in Z), 'Z not in X_k'
        s.add(w,k,k-1)
        for z in Z:
            if 1 not in s.skip: s.uf.u(s.c(z,w,ys),('Ev',z,ys,v))
            if k>=1:
                if 3 not in s.skip: s.eqfun(('E',w,z),('E',ys,z))
                if 4 not in s.skip: s.eqfun(('E',z,w),('E',z,ys))
        for z,z2 in itertools.combinations(Z,2):
            if 2 not in s.skip: s.uf.u(s.c(z,z2,w),s.c(z,z2,ys))
        if k>=1:
            if 5 not in s.skip: s.eqfun(('E',w,ys),('L',v,ys))
            if 6 not in s.skip: s.eqfun(('E',ys,w),('R',v,ys))
        if k==2 and 7 not in s.skip:
            for b in s.bs: s.eqfun(('L',b,w),('L',b,ys)); s.eqfun(('R',b,w),('R',b,ys))
        if const is not None: s.uf.u(('Ev',w,ys,v),const)   # same limit name for the whole cluster
    def close(s):
        F=UF()
        for A,B in s.eqR: F.u(A,B)
        terms=set(x for e in s.eqR for x in e)|{('E',x[1],x[2]) for x in list(s.uf.p) if x[0]=='Ev'}
        cl={}
        for t in terms: cl.setdefault(F.f(t),[]).append(t)
        def val(t,v): return ('Ev',t[1],t[2],v) if t[0]=='E' else (t[0]+'v',)+t[1:]+(v,)
        for g in cl.values():
            for v in s.levels:
                for t in g[1:]: s.uf.u(val(g[0],v),val(t,v))
    def same(s,a,b): return s.uf.f(a)==s.uf.f(b)
def lemma3(case,skip=()):
    M=Model([1,2,3],skip); M.add('y',2,2)
    for b in (1,2,3): M.eqfun(('L',b,'y'),('l',b)); M.eqfun(('R',b,'y'),('r',b))
    sym='lv' if case==1 else 'rv'
    for i,k in ((1,2),(1,3),(2,3)): M.uf.u((sym,i,k),('eps',))
    if case==1:
        M.typical('x1',1,'y',[],1); M.typical('x2',1,'y',['x1'],2); M.typical('x3',1,'y',['x1','x2'],3); S=['x1','x2','x3','y']
    else:
        M.typical('y2',2,'y',[],1); M.typical('y1',1,'y2',['y'],2); M.typical('y0',0,'y1',['y','y2'],3); S=['y0','y1','y2','y']
    M.close()
    return [M.same(M.c(*t),('eps',)) for t in itertools.combinations(S,3)]
def claim(nc=4,size=4,skip=()):
    # s_0..s_{nc-1}, s_X=y;  b = level 'b', levels v_j ;  T_b: l_b(v_j)=r_b(v_j)=0
    lv=['b']+[('v',j) for j in range(nc)]
    M=Model(lv,skip); M.add('y',2,2); M.eqfun(('L','b','y'),('l','b')); M.eqfun(('R','b','y'),('r','b'))
    s=[('s',j) for j in range(nc)]
    for j in range(nc): M.typical(s[j],2,'y',s[:j],'b')
    pts=list(s)+['y']; H={}
    for j in range(nc):           # at stage alpha_j the list contains all s_i, y and the clusters H_i, i<j
        H[j]=[]
        for t in range(size):
            x=('x',j,t); M.typical(x,1,s[j],[z for z in pts if z!=s[j]]+H[j],('v',j),const=('const',j)); H[j].append(x)
        pts+=H[j]
    for j in range(nc):
        M.uf.u(('lv','b',('v',j)),('zero',)); M.uf.u(('rv','b',('v',j)),('zero',))
    M.close()
    out={}
    one=set(M.uf.f(M.c(*t)) for t in itertools.combinations(s,3))
    out['c(s_i,s_j,s_k) one class = l_b(b)']= one=={M.uf.f(('lv','b','b'))}
    for j in range(nc):
        out['cluster %d constant'%j]= {M.uf.f(M.c(*t)) for t in itertools.combinations(H[j],3)}=={M.uf.f(('const',j))}
    # an infinite set with one colour has colour 0 (no homogeneous 4-set in colours != 0):
    M.uf.u(('lv','b','b'),('zero',))
    for j in range(nc): M.uf.u(('const',j),('zero',))
    allH=[x for j in range(nc) for x in H[j]]+['y']
    bad=[t for t in itertools.combinations(allH,3) if not M.same(M.c(*t),('zero',))]
    pat=set(tuple(sorted('X' if p=='y' else str(p[1]) for p in t)) for t in bad)
    out['triples']=len(list(itertools.combinations(allH,3))); out['not reduced to 0']=len(bad); out['bad patterns']=sorted(pat)[:6]
    # (sanity) the closure must not identify the two different constants l_b(b) and r_b(b)
    out['l_b(b) and r_b(b) kept apart']= not M.same(('lv','b','b'),('rv','b','b'))
    return out
print('Lemma 3, case eps :',lemma3(1)); print("Lemma 3, case eps':",lemma3(2))
print('Claim:',claim())
names={1:'c(z,w,y)=E(z;y)(v)',2:"c(z,z',w)=c(z,z',y)",3:'E(w;z)=E(y;z)',4:'E(z;w)=E(z;y)',5:'E(w;y)=L(y)',6:'E(y;w)=R(y)',7:'a(w)=a(y)'}
print('Controls: which conclusions survive if one clause is deleted')
for k in names:
    o=claim(3,3,(k,)); print(' ',names[k].ljust(22),'L3a',all(lemma3(1,(k,))),' L3b',all(lemma3(2,(k,))),' Claim',o['not reduced to 0']==0 and all(v for a,v in o.items() if 'constant' in a or 'one class' in a))
