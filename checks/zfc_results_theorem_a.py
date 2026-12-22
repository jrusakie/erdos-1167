"""Finite sanity check of every step of Theorem A (zfc-results.md, Section 2).

This is NOT part of the proof. It replays the proof on finite analogues: binary strings of
length n with the lexicographic order, a random "well-ordering" (any linear order of the
2^n strings), and a random linear order L on the n positions given by psi.

For many chi-homogeneous sets H it checks:
  (2) H splits into a <-initial part and a final part, one monotone each way;
      on each part P with |P| >= 3, g is constant with the predicted value c;
  (3) Claim 3: Psi is increasing (c = 0) or decreasing (c = 1) along the in-order of T(P);
  (4) phi embeds (T(P), in-order) into (P, lex);
  (5) |P| = |T(P)| + 1 (finite version of |X| <= |T| + 1);
  (6) Psi o phi^{-1} is monotone in the well-ordering: increasing if i = 0, decreasing if
      i = 1. In the infinite case this is what makes Psi[T] well-ordered (i = 0) or
      conversely well-ordered (i = 1).
Run: python3 checks/zfc_results_theorem_a.py                 (random cases, about 1 second)
     python3 checks/zfc_results_theorem_a.py --exhaustive    (adds all cases for n = 3, about 5 minutes)
Standard library only.
"""
import itertools
import random
import sys


def delta(x, y):
    for k, (a, b) in enumerate(zip(x, y)):
        if a != b:
            return k
    raise ValueError("equal strings")


def g(A, psi):
    u, v, w = sorted(A)  # lexicographic order of tuples
    e1, e2 = delta(u, v), delta(v, w)
    assert e1 != e2, "Fact L"
    return 0 if psi[e1] < psi[e2] else 1


def chi(A, psi, rank):
    a0, a1, a2 = sorted(A, key=lambda x: rank[x])  # the "well-ordering"
    if a1 > a0 and a1 > a2:
        return 1  # peak
    if a1 < a0 and a1 < a2:
        return 0  # valley
    if a0 < a1 < a2:
        return g(A, psi)
    return 1 - g(A, psi)


def nodes(P):
    return {x[:delta(x, y)] for x, y in itertools.combinations(P, 2)}


def inkey(t):
    return t + (0.5,)


def check_part(P, i, psi, rank, inc):
    """P: a monotone part of an i-homogeneous set, |P| >= 3."""
    c = i if inc else 1 - i
    vals = {g(A, psi) for A in itertools.combinations(P, 3)}
    assert vals == {c}, ("g not constant with predicted value", vals, c)
    T = sorted(nodes(P), key=inkey)
    Psi = [psi[len(t)] for t in T]
    pairs = list(zip(Psi, Psi[1:]))
    if c == 0:
        assert all(a < b for a, b in pairs), "Claim 3 (c=0)"
    else:
        assert all(a > b for a, b in pairs), "Claim 3 (c=1)"
    if inc:
        phi = [min(x for x in P if x[:len(t) + 1] == t + (1,)) for t in T]
    else:
        phi = [max(x for x in P if x[:len(t) + 1] == t + (0,)) for t in T]
    assert all(a < b for a, b in zip(phi, phi[1:])), "step 4: phi embedding"
    assert len(P) == len(T) + 1, "step 5"
    # step 6: Psi(t) as a function of the rank of phi(t) in the well-ordering
    order = sorted(range(len(T)), key=lambda k: rank[phi[k]])
    seq = [Psi[k] for k in order]
    if i == 0:
        assert all(a < b for a, b in zip(seq, seq[1:])), "step 6 (i=0)"
    else:
        assert all(a > b for a, b in zip(seq, seq[1:])), "step 6 (i=1)"


def check_homogeneous(H, i, psi, rank):
    Hs = sorted(H, key=lambda x: rank[x])
    if i == 0:  # no peak: H_1 = elements with a lex-smaller predecessor
        H1 = [y for k, y in enumerate(Hs) if any(x < y for x in Hs[:k])]
    else:  # no valley: H_1 = elements with a lex-larger predecessor
        H1 = [y for k, y in enumerate(Hs) if any(x > y for x in Hs[:k])]
    H0 = [y for y in Hs if y not in H1]
    assert Hs[:len(H0)] == H0, "H_0 is an initial segment"
    agree = lambda P: all(a < b for a, b in zip(P, P[1:]))
    opp = lambda P: all(a > b for a, b in zip(P, P[1:]))
    if i == 0:
        assert agree(H1) and opp(H0), "step 2 (i=0)"
        parts = [(H1, True), (H0, False)]
    else:
        assert opp(H1) and agree(H0), "step 2 (i=1)"
        parts = [(H0, True), (H1, False)]
    for P, inc in parts:
        if len(P) >= 3:
            check_part(P, i, psi, rank, inc)


def grow(S, psi, rank, rng, target):
    """Greedily grow a chi-homogeneous set from a random triple."""
    H = rng.sample(S, 3)
    i = chi(H, psi, rank)
    cand = [x for x in S if x not in H]
    rng.shuffle(cand)
    for x in cand:
        if len(H) >= target:
            break
        if all(chi((x, a, b), psi, rank) == i for a, b in itertools.combinations(H, 2)):
            H.append(x)
    return H, i


def main(seed=1, exhaustive=False):
    rng = random.Random(seed)
    total = 0
    sizes = {}
    for n, runs in [(3, 3000), (4, 3000), (5, 3000), (6, 2000), (7, 600)]:
        S = list(itertools.product((0, 1), repeat=n))
        for _ in range(runs):
            psi = list(range(n))
            rng.shuffle(psi)
            perm = S[:]
            rng.shuffle(perm)
            rank = {x: k for k, x in enumerate(perm)}
            H, i = grow(S, psi, rank, rng, target=rng.randint(3, 12))
            check_homogeneous(H, i, psi, rank)
            total += 1
            sizes[len(H)] = sizes.get(len(H), 0) + 1
    print("random homogeneous sets checked:", total, "sizes:", dict(sorted(sizes.items())))
    if not exhaustive:
        print("all assertions passed")
        return
    # exhaustive for n = 3: every order of the 8 strings, every psi, every subset
    S = list(itertools.product((0, 1), repeat=3))
    count = 0
    for perm in itertools.permutations(S):
        rank = {x: k for k, x in enumerate(perm)}
        for psi in itertools.permutations(range(3)):
            for k in range(3, 9):
                for H in itertools.combinations(S, k):
                    cols = {chi(A, psi, rank) for A in itertools.combinations(H, 3)}
                    if len(cols) == 1:
                        check_homogeneous(list(H), cols.pop(), psi, rank)
                        count += 1
    print("exhaustive n=3 homogeneous sets checked:", count)
    print("all assertions passed")


if __name__ == "__main__":
    main(exhaustive="--exhaustive" in sys.argv[1:])
