import itertools, random
random.seed(7)
# (a) 3.3: no homogeneous 4-set in the colours (1,j),(2,j) when e has no positive monochromatic triangle and e(i,i)=0
bad = 0; tot = 0
for trial in range(4000):
    m = random.randint(2, 7); k = random.randint(1, 4); n = random.randint(5, 9)
    e = {}
    for i in range(m): e[i, i] = 0
    for i, j in itertools.combinations(range(m), 2):
        opts = [0] + [c for c in range(1, k+1) if not any(e.get((h, i)) == c and e.get((h, j)) == c for h in range(i))
                      and not any(e.get((i, h)) == c and e.get((h, j)) == c for h in range(i+1, j))
                      and not any(e.get((i, h)) == c and e.get((j, h)) == c for h in range(j+1, m))]
        c = random.choice(opts); e[i, j] = c; e[j, i] = c
    for t in itertools.combinations(range(m), 3):
        c = e[t[0], t[1]]; assert not (c and c == e[t[0], t[2]] == e[t[1], t[2]])
    q = {(x, y): random.randrange(m) for x, y in itertools.combinations(range(n), 2)}
    def d(x, y, z):
        c = e[q[x, y], q[x, z]]
        if c: return (1, c)
        c = e[q[x, z], q[y, z]]
        return (2, c) if c else 0
    for s in itertools.combinations(range(n), 4):
        cols = {d(*t) for t in itertools.combinations(s, 3)}
        tot += 1
        if len(cols) == 1 and 0 not in cols: bad += 1
print("3.3: 4-sets tested", tot, "positive homogeneous:", bad)
# (b) Lemma 1.1: y is determined by the colour sequence along P(y); the classes P_alpha are homogeneous
for trial in range(3000):
    n = random.randint(2, 40); g = random.randint(1, 4)
    f = {(a, b): random.randrange(g) for a, b in itertools.combinations(range(n), 2)}
    seen = {}
    for y in range(n):
        P = []
        for x in range(y):
            if all(f[a, x] == f[a, y] for a in P): P.append(x)
        c = tuple(f[p, y] for p in P)
        assert c not in seen, "not injective"; seen[c] = y
        for col in range(g):
            Q = [a for a in P if f[a, y] == col]
            assert all(f[a, b] == col for a, b in itertools.combinations(Q, 2))
print("1.1: ok")
# (c) the exponent-3 to 4 colouring used for r = 3 (g(x0,x1) >= g(x1,x2) < g(x2,x3)): no homogeneous 5-set in colour 1
for trial in range(2000):
    n = 8; g = {(a, b): random.randrange(4) for a, b in itertools.combinations(range(n), 2)}
    F = lambda s: int(g[s[0], s[1]] >= g[s[1], s[2]] < g[s[2], s[3]])
    for s in itertools.combinations(range(n), 5):
        assert not all(F(t) for t in itertools.combinations(s, 4))
print("r=3 colouring: ok")
