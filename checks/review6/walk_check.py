"""Test of property (6): q(x,z) = max(s_z, q(x,delta)) for eta_z < x < delta, on a coherent C-sequence on omega^3.
Ordinals w^2*a + w*b + c are triples (a,b,c).  Clubs (coherent, with many limit points):
  t = (a,b,0), b>=1 : C_t = {(a,0,0)+xi : 0 < xi < w*b}      (limit points (a,b',0), b'<b)
  t = (a,0,0), a>=1 : C_t = {(a-1,0,0)+xi : 0 < xi < w^2}    (limit points (a-1,b',0))
  t = s+1           : C_t = {s}
Check of coherence: C_t cap delta = C_delta for limit points delta of C_t (here by the formulas).
The value a(|C cap x|) is replaced by the order type of C cap x, (a fortiori test: any monotone function of the initial segment works).
"""
import itertools
def is_succ(t): return t[2] > 0
def nxt(t, x):
    """min(C_t \\ x), x < t"""
    if is_succ(t): return (t[0], t[1], t[2]-1)
    base = (t[0], 0, 0) if t[1] > 0 else (t[0]-1, 0, 0)
    first = (base[0], 0, 1)
    return max(x, first) if x > base else first
def ot(t, x):
    """order type of C_t cap x as (b,c) = w*b+c"""
    if is_succ(t): return (0, 0)              # x <= s, C_t cap x empty
    base = (t[0], 0, 0) if t[1] > 0 else (t[0]-1, 0, 0)
    if x <= base: return (0, 0)
    # x = base + w*b + c, C_t cap x = {base+xi : 0<xi<w*b+c}
    b, c = x[1], x[2]
    if b == 0: return (0, c-1) if c >= 1 else (0, 0)
    return (b, c)
def in_C(t, d):
    if is_succ(t): return d == (t[0], t[1], t[2]-1)
    base = (t[0], 0, 0) if t[1] > 0 else (t[0]-1, 0, 0)
    return base < d < t
def walk(z, x):
    w = [z]
    while w[-1] != x:
        assert w[-1] > x, (z, x, w)
        w.append(nxt(w[-1], x))
    return w
def q(x, z): return max(ot(t, x) for t in walk(z, x)[:-1])

A, B, Cc = 4, 5, 14
ords = [(a,b,c) for a in range(A) for b in range(B) for c in range(Cc)]
limits = [(a,b,0) for a in range(A) for b in range(B) if (a,b) != (0,0)]
caseA = caseB = len1 = 0; tested = 0
for z in [(a,b,c) for a in range(A) for b in range(B) for c in (0,1,2,5)]:
    for d in limits:
        if not d < z: continue
        w = walk(z, d); t = w[-2]; n = len(w)-1
        limpt = (not is_succ(t)) and in_C(t, d)              # here every limit element of C_t is a limit point of C_t
        # the s_z of the text
        if limpt: s = max([ot(v, d) for v in w[:n-1]] + [(0,0)]); caseB += 1
        else: s = max(ot(v, d) for v in w[:n]); caseA += 1
        if n == 1: len1 += 1
        # coherence at limit points
        if limpt:
            for x in ords:
                if x < d: assert in_C(t, x) == in_C(d, x), (t, d, x)
        # x close to delta
        if d[1] > 0: near = [(d[0], d[1]-1, c) for c in range(3, 40)]
        else: near = [(d[0]-1, b, c) for b in range(6, 12) for c in range(0, 8)]
        for x in near:
            assert q(x, z) == max(s, q(x, d)), (x, d, z, w, s, q(x,z), q(x,d))
            tested += 1
print("cases: not a limit point", caseA, " limit point", caseB, " walks of length 1:", len1, " equalities tested:", tested)
