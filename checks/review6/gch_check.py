"""Sanity test of Theorem 2.1 of positive.md.

Oracle = EHMR84 Theorem 36.2 (exponent 2, GCH) and Theorem 42.1 (exponent 3, GCH), read from
the page images (pp. 227, 259-260).  The case analysis of the proof of Theorem 2.1 is executed as
an algorithm; every claim it makes on the way is compared with the oracle.

Infinite cardinals: elements of a finite chain, given by position, with successor / cofinality /
large-cardinal type.  Targets: blocks (value, multiplicity) and cofinal blocks Cof(tau, m, sing):
m targets below tau, m of them above every nu < tau, all singular (sing=True) or all regular.
"""
import itertools, random, sys

class Card:
    def __init__(s, name, kind, ref=None, limsing=False):
        s.name, s.kind, s.ref, s.limsing = name, kind, ref, limsing  # kind: omega succ sing inacc wc
    def __repr__(s): return s.name

CH = []; BY = {}
def add(name, kind, ref=None, limsing=False):
    c = Card(name, kind, BY[ref] if ref else None, limsing); c.i = len(CH); CH.append(c); BY[name] = c
def tower(name, n):
    prev = name
    for k in range(1, n + 1):
        nm = f"{name}+{k}"; add(nm, "succ", prev); prev = nm

add("w", "omega"); tower("w", 3)                       # aleph_0..aleph_3
add("Aw", "sing", "w"); tower("Aw", 3)                 # aleph_omega
add("Aw2", "sing", "w"); tower("Aw2", 2)               # aleph_{omega.2}  (not a limit of singulars)
add("Aw1", "sing", "w+1", True); tower("Aw1", 3)       # aleph_{omega_1}
add("Aw_2", "sing", "w+2", True); tower("Aw_2", 2)     # aleph_{omega_2}
add("Aw_w", "sing", "w", True); tower("Aw_w", 3)       # aleph_{omega_omega}
add("Aw_w+1", "sing", "Aw+1", True) if False else add("A[w+1]", "sing", "Aw+1", True); tower("A[w+1]", 3)  # aleph_{omega_{omega+1}}
add("A[w1]", "sing", "w+1", True); tower("A[w1]", 2)   # aleph_{omega_{omega_1}}
add("A[w1+1]", "sing", "Aw1+1", True); tower("A[w1+1]", 2)
add("AA[w+1]", "sing", "Aw+1", True); tower("AA[w+1]", 2)            # aleph_{omega_{omega_{omega+1}}}
add("A[A[w+1]+1]", "sing", "A[w+1]+1", True); tower("A[A[w+1]+1]", 2)  # cofinality (aleph_{omega_{omega+1}})^+
add("I", "inacc", None, True); tower("I", 3)
add("I_w", "sing", "w"); tower("I_w", 2)               # aleph_{I+omega}
add("I_I", "sing", "I", True); tower("I_I", 2)         # cofinality I
add("I_I+", "sing", "I+1", True); tower("I_I+", 2)     # cofinality I^+
add("I_II+", "sing", "I_I+1", True); tower("I_II+", 2) # cofinality (I_I)^+, I_I singular of cofinality I
add("W", "wc", None, True); tower("W", 3)
add("W_W", "sing", "W", True); tower("W_W", 2)
add("W_W+", "sing", "W_W+1", True); tower("W_W+", 2)

INF = Card
def isinf(x): return isinstance(x, Card)
def lt(a, b):
    if isinf(a) and isinf(b): return a.i < b.i
    if isinf(a): return False
    if isinf(b): return True
    return a < b
def le(a, b): return not lt(b, a)
def mx(a, b): return b if lt(a, b) else a
def csum(xs):
    t = 0
    for x in xs:
        if isinf(x) or isinf(t): t = mx(t, x)
        else: t = t + x
    return t
def regular(c): return c.kind != "sing"
def cf(c): return c.ref if c.kind == "sing" else c
def succ(c):
    n = CH[c.i + 1] if c.i + 1 < len(CH) else None
    if n is None or n.kind != "succ" or n.ref is not c: raise KeyError("no succ of " + c.name)
    return n
def le_succ(a, b):   # a <= b^+
    return le(a, b) or (isinf(a) and a.kind == 'succ' and a.ref is b)
def pred(c): return c.ref if c.kind == "succ" else c     # kappa^-
def ramsey(c): return c.kind in ("omega", "wc")          # c -> (c)^2_2, for regular c

# ---------- families of targets: list of ('B', value, mult) or ('C', tau, mult, sing)
def total(F): return csum(b[2] for b in F)
def finite_targets(F): return [b for b in F if b[0] == 'B' and not isinf(b[1])]
def inf_blocks(F): return [b for b in F if b[0] == 'C' or isinf(b[1])]
def sup(F):
    s = 0
    for b in F: s = mx(s, b[1])
    return s
def count_eq(F, v): return csum(b[2] for b in F if b[0] == 'B' and b[1] == v)
def has_regular_inf(F):
    return any((b[0] == 'C' and not b[3]) or (b[0] == 'B' and isinf(b[1]) and regular(b[1])) for b in F)
def all_le(F, v):      # every target <= v
    return all(le(b[1], v) for b in F)        # cofinal block: all below tau, sup tau
def all_lt_bounded(F, v):   # some sigma < v bounds all the targets
    return all(lt(b[1], v) for b in F)
def drop_one_max(F):
    """remove one largest target (if the sup is attained); otherwise remove nothing relevant"""
    m = sup(F)
    G = []; done = False
    for b in F:
        if not done and b[0] == 'B' and b[1] == m:
            done = True
            if isinf(b[2]): G.append(b)
            elif b[2] > 1: G.append(('B', b[1], b[2] - 1))
        else: G.append(b)
    return G

def cr(k): return cf(pred(cf(k)))
def com(k): c = cf(k); return 1 if (ramsey(c) or c.kind == "succ") else 0

def cond7(k, F):
    if not all_le(F, k): return False
    R = drop_one_max(F); c = cr(k)
    if not lt(total(R), c): return False
    if com(k): return all_le(R, c) and not any(b[0] == 'C' and b[1] is c for b in R)
    return all_lt_bounded(R, c)
def cond8(k, F):
    if k.kind == "succ":
        t = pred(k)
        if not all_le(F, t) or not lt(total(F), t): return False
        if any(b[0] == 'C' and b[1] is t for b in F): return False
        return lt(count_eq(F, t), cf(t))
    return lt(total(F), k) and all_lt_bounded(F, k)
def pos2(k, F): return cond7(k, F) or cond8(k, F)           # Theorem 36.2

def exc3(lam, F):      # Exception 3 of Theorem 42.1 for superscript 3 and base lam^+
    if lam.kind != "sing": return False
    c = cf(lam)
    if c.kind != "succ" or not lt(cr(lam), pred(c)): return False
    if sup(F) is not lam: return False
    infs = inf_blocks(F)
    if len(infs) != 1 or infs[0][0] != 'B' or infs[0][2] != 1: return False
    mu = total(finite_targets(F))
    return le(cr(lam), mu) and lt(mu, pred(c))

class Bad(Exception): pass
def need(x, msg):
    if not x: raise Bad(msg)

def ncolours(F): return total(F)

def theorem21(lam, F):
    """Returns 'vacuous' (the proof derives a contradiction from lam -/-> F) or 'neg' or 'E'."""
    rho = ncolours(F)
    if any(lt(lam, b[1]) for b in F): return ('neg', 'K5')
    I = inf_blocks(F); nI = total(I); fin = finite_targets(F); mu = total(fin)
    if not I:
        return ('neg-or-vac', 'K1e')
    if nI == 1:
        kap = I[0][1]
        if not isinf(mu): return ('vacuous', 'finite mu')
        if regular(kap): return ('neg-or-vac', 'K2')
        if le_succ(lam, mu): return ('neg', 'lam<=2^mu')
        if le_succ(kap, mu): return ('vacuous', 'ER')
        if lt(kap, lam): return ('vacuous', '1.1')
        need(kap is lam, 'lam=kap')
        if le_succ(cf(kap), mu): return ('neg', 'K3')
        chi = cf(kap)
        # 1.3(b)+1.2: contradiction unless chi = nu^+, cf nu <= mu < nu
        if chi.kind == "succ" and le(cf(pred(chi)), mu) and lt(mu, pred(chi)):
            need(pred(chi).kind == "sing", 'tau singular'); return ('E', '')
        return ('vacuous', '1.2')
    # at least two infinite targets
    if has_regular_inf(F): return ('neg-or-vac', 'K1a')
    def give(used, tag):
        """used: list of (kappa'-block, bounding test) ; check with the oracle"""
        need(not pos2(lam, used), f"{tag}: oracle says lam -> kappa'"); return ('neg', tag)
    if isinf(rho) and le_succ(lam, rho):
        return give([('B', 3, rho)], 'lam<=2^rho')
    need(lt(rho, lam), 'rho<lam')
    if lam.kind == "succ":                                        # Case 1
        tau = pred(lam); need(lt(rho, tau), 'rho<tau'); need(all_le(I, tau), 'targets<=tau')
        big = [b for b in I if b[1] is tau]                        # targets (co)final in tau or equal to tau
        nbig = total(big)
        if lt(nbig, cf(tau)): return ('vacuous', 'case1 1.1')
        need(tau.kind == "sing", 'tau singular')
        return give([('C', tau, cf(tau), False)], 'case1 1.4b')
    if regular(lam):                                               # Case 2
        need(all(lt(b[1], lam) for b in I), 'case 2 bound') ; return ('vacuous', 'case2')
    chi = cf(lam)                                                  # Case 3
    if lt(sup(I), lam): return ('vacuous', '3a')
    att = count_eq(I, lam)
    if att == 0:
        need(any(b[0] == 'C' and b[1] is lam for b in I), '3b shape')
        return give([('C', lam, chi, False), ('B', succ(chi), 1)], '3b')
    rest = drop_one_max(I)
    if any(lt(chi, b[1]) or (b[0] == 'C' and lt(chi, b[1])) for b in rest):
        return give([('B', lam, 1), ('B', succ(chi), 1)], '3c')
    # 3d
    need(lt(CH[0], chi), 'chi>omega')
    rhop = total(rest) if not fin else csum([total(rest), mu])
    if isinf(rhop) and le_succ(chi, rhop): return give([('B', lam, 1), ('B', 3, rhop)], '3d rho big')
    # (this test stood before the previous line in the referee's version; there it gave a false alarm for
    # chi many targets below chi with supremum chi, which the previous line settles, as in the text)
    need(all(lt(b[1], chi) for b in rest), '3d: below chi')
    m = mx(CH[0], mx(rhop, sup(rest)))                            # least infinite mu
    # nu^m < chi for all nu < chi ?   (GCH)
    if chi.kind == "succ" and le(pred(chi), m): bad = True        # 2^m = chi
    elif chi.kind == "succ" and le(cf(pred(chi)), m): bad = True
    else: bad = False
    if not bad: return ('vacuous', '3d 1.2')
    tau = pred(chi); need(tau.kind == "sing", '3d tau singular')
    need(le(cf(tau), m) and le(m, tau), '3d cf tau<=mu<=tau')
    th = cf(tau)
    if any(lt(th, b[1]) for b in rest): return give([('B', lam, 1), ('B', succ(th), 1)], '3d 1.4a')
    need(all(lt(b[1], th) for b in rest), '3d below theta'); need(le(th, rhop), "3d rho'>=theta")
    return give([('B', lam, 1), ('B', 3, th)], '3d 1.4c')

def run(lam, F, stats):
    neg = not (all_le(F, lam) and pos2(lam, F))
    ans, tag = theorem21(lam, F)
    key = (ans, tag, 'neg' if neg else 'pos'); stats[key] = stats.get(key, 0) + 1
    if ans == 'vacuous': need(not neg, f"proof says hypothesis impossible, oracle says {lam} -/-> F")
    if ans == 'neg': need(neg, "proof gives 2^lam -/-> although lam -> F (contradicts stepping up)")
    if ans == 'E':
        need(neg, "E with positive relation"); need(exc3(lam, F), "E but not Exception 3")
    elif all_le(F, lam): need(not exc3(lam, F), "Exception 3 but the proof does not say E")

def blocks(lam):
    """all blocks with values <= lam (plus one value above lam)"""
    mults = [1, 2] + [c for c in CH if c.i <= min(lam.i + 1, len(CH) - 1)]
    vals = [3, 5] + [c for c in CH if c.i <= min(lam.i + 1, len(CH) - 1)]
    out = [('B', v, m) for v in vals for m in mults]
    for t in CH:
        if t.i <= lam.i and t.kind in ("sing", "inacc", "wc"):
            for m in mults:
                if isinf(m) and le(cf(t), m):
                    out.append(('C', t, m, False))
                    if t.limsing: out.append(('C', t, m, True))
    return out

def targeted(lam):
    out = []
    below = [c for c in CH if c.i <= lam.i]
    fin = [None] + [('B', 3, m) for m in [1, 2] + below]
    # exactly one infinite target, any number of finite ones
    for k in below:
        for f in fin[1:]: out.append([('B', k, 1), f])
    if lam.kind == "sing":
        chi = cf(lam)
        small = []
        for c in CH:
            if c.i <= chi.i + 1 and c.kind == "sing":
                for m in [1, 2] + [d for d in CH if d.i <= chi.i + 1]:
                    small.append(('B', c, m))
                    if isinf(m) and le(cf(c), m) and c.limsing: small.append(('C', c, m, True))
        for b in small:
            for f in fin:
                out.append([('B', lam, 1), b] + ([f] if f else []))
        if len(small) < 150:
            for b, b2 in itertools.combinations(small, 2):
                for f in random.sample(fin, min(6, len(fin))):
                    out.append([('B', lam, 1), b, b2] + ([f] if f else []))
    return out

if __name__ == "__main__":
    random.seed(1167)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    stats = {}; tests = 0; skipped = 0
    lams = [c for c in CH if c.i + 3 < len(CH)]
    for lam in lams:
        B = blocks(lam)
        singular = [b for b in B if (b[0] == 'C' and b[3]) or (b[0] == 'B' and isinf(b[1]) and not regular(b[1]))]
        fam = []
        # exhaustive: two blocks when small, random up to 4 blocks otherwise
        pairs = list(itertools.combinations_with_replacement(singular, 2)) if len(singular) < 260 else []
        fam += [list(p) for p in pairs]
        for _ in range(N):
            k = random.choice([1, 2, 2, 3, 3, 4])
            src = singular if (singular and random.random() < .6) else B
            f = [random.choice(src) for _ in range(k)]
            if random.random() < .5:
                f.append(('B', random.choice([3, 5]), random.choice([1, 2] + [c for c in CH if c.i <= lam.i])))
            fam.append(f)
        fam += targeted(lam)
        for F in fam:
            t = total(F)
            if t == 1: continue
            try:
                run(lam, F, stats); tests += 1
            except KeyError: skipped += 1
            except Bad as e:
                print("PROBLEM", lam, F, e); sys.exit(1)
    print("tests", tests, "skipped (successor outside the chain)", skipped)
    for k in sorted(stats, key=str): print(k, stats[k])
