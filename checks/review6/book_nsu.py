"""NSU against the book, all exponents r = 2..5 (EHMR84 Theorem 36.2 for r=2, Theorem 42.1 for r>=3).
Oracle value: True / False / None (None = Exception 3, not decided by the book).
Also tests the two claims in the proof of Proposition 2.2 of the live positive.md (exponent 3, one infinite
singular target, finitely many finite ones): lam > kappa  => relation true;  lam = kappa => relation false."""
import random, itertools, sys, collections
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gch_check import *
import gch_check as g

def pm(k, i):
    for _ in range(i): k = pred(k)
    return k
def h(k):
    i = 0
    while k.kind == "succ": k = pred(k); i += 1
    return i
def exc3_gen(K, F):
    return exc3(K, F)          # same condition on K = kappa^{-(r-2)}, checked against p. 260
def oracle(k, r, F):
    if r == 2: return all_le(F, k) and pos2(k, F)
    K = pm(k, r - 2)
    if not all_le(F, K): return False                       # a)
    if h(k) >= r - 2 or (regular(K) and ramsey(K)):         # (o')
        if pos2(K, F): return True
        return None if exc3_gen(K, F) else False            # b)
    return lt(total(F), K) and all_lt_bounded(F, K)         # c)
def plus1(F): return [(b[0], b[1] if isinf(b[1]) else b[1] + 1) + tuple(b[2:]) for b in F]
def shift(F, d): return [(b[0], b[1] if isinf(b[1]) else b[1] + d) + tuple(b[2:]) for b in F]

random.seed(5); cnt = collections.Counter(); p22 = collections.Counter()
lams = [c for c in CH if c.i + 3 < len(CH)]
for lam in lams:
    try: up = succ(lam)
    except KeyError: continue
    B = blocks(lam)
    fam = [[random.choice(B) for _ in range(random.choice([1, 2, 2, 3, 4]))] for _ in range(6000)] + targeted(lam)
    for F in fam:
        if total(F) == 1: continue
        for r in (2, 3, 4, 5):
            G = shift(F, r - 2)                  # finite targets 3,5 -> r+1, r+3
            a, b = oracle(lam, r, G), oracle(up, r + 1, plus1(G))
            cnt[(r, a, b)] += 1
            if a is False and b is True: print("CONFLICT", lam, r, G); sys.exit(1)
        I, fin = inf_blocks(F), finite_targets(F)
        if total(I) == 1 and I[0][0] == 'B' and not regular(I[0][1]) and le(I[0][1], lam) and fin and not isinf(total(fin)):
            v = oracle(lam, 3, shift(F, 1)); same = I[0][1] is lam
            p22[('lam=kappa' if same else 'lam>kappa', v)] += 1
            if v is not (not same): print("2.2 PROBLEM", lam, F, v); sys.exit(1)
for k in sorted(cnt, key=str): print("r,base,conclusion", k, cnt[k])
print(dict(p22))
