#!/usr/bin/env python3
"""Verificador de las deducciones finitas de 6.1, 6.2 y 6.4 de counterexample.md.

Se modelan solo las reglas del texto:
  (5.2)  si B_a(t) es safe:     c(t)    = valor de h_a(t) en G_a
  (5.5)  si B_a(z;y) es safe:   E(z;y)  = valor de E^_a(z;y) en G_a
  (5.9)  si B_a(y) es safe:     a(y)    = valor de A^_a(y) en G_a
  (5.4)  E(z;y)(v) = valor de eps^a_y(z) en G_a, a = c_v
  (5.8)  a^<_b(y), a^>_b(y) = valores de a^<_a(y), a^>_a(y) en G_a, a = c_b
y las igualdades de nombres de 5.4 (tipicidad). Los conjuntos que se declaran safe son
EXACTAMENTE los que enumera el texto en cada paso. Todo lo demas falla con KeyError/Assertion.
Uso: python3 -I check_inference.py
"""
from itertools import combinations


class Closure:
    """Union-find sobre terminos, con la congruencia E=E' => E(v)=E'(v), a=a' => a^<_b=a'^<_b, a^>_b=a'^>_b."""

    def __init__(self):
        self.par = {}

    def find(self, x):
        self.par.setdefault(x, x)
        while self.par[x] != x:
            self.par[x] = self.par[self.par[x]]
            x = self.par[x]
        return x

    def eq(self, x, y):
        self.par[self.find(x)] = self.find(y)

    def same(self, x, y):
        return self.find(x) == self.find(y)


class Model:
    def __init__(self, order):
        self.pos = {p: i for i, p in enumerate(order)}   # orden de los puntos como ordinales
        self.u = Closure()
        self.levels = {}          # alpha -> indice
        self.funcs = set()        # terminos funcion chi -> omega
        self.astar = set()        # puntos y con a(y) considerado
        self.idx = set()          # indices de nivel en juego

    # ---- terminos
    def h(self, al, *t):
        assert len(set(t)) == 3
        return ('h', al, frozenset(t))

    def level(self, al, v):
        self.levels[al] = v
        self.idx.add(v)

    # ---- tipicidad (Lema 5.4)
    def typical(self, w, k, y, Z, al):
        assert w != y and w not in Z and y not in Z
        assert self.pos[w] < self.pos[y], 'w<y'
        for z in Z:
            assert (self.pos[z] < self.pos[w]) == (self.pos[z] < self.pos[y]), ('5.4(i)', w, y, z)
        eq = self.u.eq
        for z in Z:                                                       # (ii)
            eq(self.h(al, z, w, y), ('eps', al, y, z))
        for z, z2 in combinations(Z, 2):
            eq(self.h(al, z, z2, w), self.h(al, z, z2, y))
        if k >= 1:                                                        # (iii)
            for z in Z:
                eq(('Eh', al, w, z), ('Eh', al, y, z))
                eq(('Eh', al, z, w), ('Eh', al, z, y))
            eq(('Eh', al, w, y), ('ah<', al, y))
            eq(('Eh', al, y, w), ('ah>', al, y))
        if k == 2:                                                        # (iv)
            eq(('Ah', al, w), ('Ah', al, y))

    # ---- conjuntos safe
    def safe_triple(self, al, *t):
        self.u.eq(('c', frozenset(t)), self.h(al, *t))

    def safe_E(self, al, z, y):
        assert z != y
        self.u.eq(('E', z, y), ('Eh', al, z, y))
        self.funcs.add(('E', z, y))

    def safe_a(self, al, y):
        self.u.eq(('a', y), ('Ah', al, y))
        self.astar.add(('a', y))

    # ---- cierre por congruencia y por las definiciones (5.4), (5.8)
    def close(self, points):
        u = self.u
        for al, v in self.levels.items():
            for y in points:
                for z in points:
                    if z != y:
                        u.eq(('Ev', ('E', z, y), v), ('eps', al, y, z))    # (5.4)
                u.eq(('a<', ('a', y), v), ('ah<', al, y))                  # (5.8)
                u.eq(('a>', ('a', y), v), ('ah>', al, y))
        fterms = [('E', z, y) for z in points for y in points if z != y]
        aterms = [('a', y) for y in points] + [('a*',)]
        aval = [(s, a, b) for a in aterms for b in self.idx for s in ('a<', 'a>')]
        allf = fterms + aval
        changed = True
        while changed:
            changed = False
            for a, a2 in combinations(aterms, 2):
                if u.same(a, a2):
                    for b in self.idx:
                        for s in ('a<', 'a>'):
                            if not u.same((s, a, b), (s, a2, b)):
                                u.eq((s, a, b), (s, a2, b)); changed = True
            rep = {}
            for f in allf:
                r = u.find(f)
                if r in rep:
                    for v in self.idx:
                        if not u.same(('Ev', f, v), ('Ev', rep[r], v)):
                            u.eq(('Ev', f, v), ('Ev', rep[r], v)); changed = True
                else:
                    rep[r] = f

    def c(self, *t):
        return ('c', frozenset(t))


def star(side, b, v):
    return ('Ev', (side, ('a*',), b), v)


def lemma_61_case_eps():
    m = Model(['x1', 'x2', 'x3', 'y'])
    P = ['x1', 'x2', 'x3', 'y']
    m.level('al1', 'b1'); m.level('al2', 'b2'); m.level('al3', 'b3')
    m.u.eq(('a', 'y'), ('a*',))                                   # p_1 decide a(y) = a*
    m.typical('x1', 1, 'y', [], 'al1');            m.safe_E('al1', 'x1', 'y')
    m.typical('x2', 1, 'y', ['x1'], 'al2');        m.safe_E('al2', 'x2', 'y'); m.safe_triple('al2', 'x1', 'x2', 'y')
    m.typical('x3', 1, 'y', ['x1', 'x2'], 'al3')
    for t in combinations(P, 3):
        m.safe_triple('al3', *t)
    m.close(P)
    want = {('x1', 'x2', 'y'): ('b1', 'b2'), ('x1', 'x3', 'y'): ('b1', 'b3'),
            ('x2', 'x3', 'y'): ('b2', 'b3'), ('x1', 'x2', 'x3'): ('b1', 'b2')}
    for t, (b, v) in want.items():
        assert m.u.same(m.c(*t), star('a<', b, v)), t
    print('6.1 caso eps  : las 4 ternas valen a*^<_{b_i}(b_k), i<k            OK')


def lemma_61_case_eps_prime():
    P = ['y0', 'y1', 'y2', 'y']
    m = Model(P)
    m.level('al1', 'b1'); m.level('al2', 'b2'); m.level('al3', 'b3')
    m.u.eq(('a', 'y'), ('a*',))
    m.typical('y2', 2, 'y', [], 'al1')
    m.safe_E('al1', 'y', 'y2'); m.safe_a('al1', 'y'); m.safe_a('al1', 'y2')
    m.typical('y1', 1, 'y2', ['y'], 'al2')
    m.safe_E('al2', 'y2', 'y1'); m.safe_E('al2', 'y', 'y1'); m.safe_E('al2', 'y', 'y2')
    m.safe_triple('al2', 'y', 'y1', 'y2')
    m.typical('y0', 0, 'y1', ['y', 'y2'], 'al3')
    for t in combinations(P, 3):
        m.safe_triple('al3', *t)
    m.close(P)
    want = {('y', 'y1', 'y2'): ('b1', 'b2'), ('y', 'y0', 'y1'): ('b1', 'b3'),
            ('y2', 'y0', 'y1'): ('b2', 'b3'), ('y', 'y2', 'y0'): ('b1', 'b2')}
    for t, (b, v) in want.items():
        assert m.u.same(m.c(*t), star('a>', b, v)), t
    print("6.1 caso eps' : las 4 ternas valen a*^>_{b_i}(b_k), i<k            OK")


def section_62_64(nclusters=5, size=4):
    """chi se trunca a nclusters; s_chi = y. Orden: H_0 < s_0 < H_1 < s_1 < ... < y."""
    J = list(range(nclusters)); top = nclusters
    s = {j: f's{j}' for j in J}; s[top] = 'y'
    H = {j: [f'x{j}.{i}' for i in range(size)] for j in J}
    order = []
    for j in J:
        order += H[j] + [s[j]]
    order.append('y')
    m = Model(order)
    m.level('al', 'b')
    for j in J:
        m.level(f'al{j}', f'v{j}')
    m.u.eq(('a', 'y'), ('a*',))
    # 6.2
    for j in J:
        m.typical(s[j], 2, 'y', [s[i] for i in J if i < j], 'al')
    idx = J + [top]
    for i in idx:
        for j in idx:
            if i != j:
                m.safe_E('al', s[i], s[j])
    for i, j, k in combinations(idx, 3):
        m.safe_triple('al', s[i], s[j], s[k])
    # 6.3 / 6.4: conjuntos de 𝓑(j, alpha_j), ni uno mas
    for j in J:
        al = f'al{j}'
        Z = [s[i] for i in idx if i != j] + [x for i in J if i < j for x in H[i]]
        for n, x in enumerate(H[j]):
            m.typical(x, 1, s[j], Z + H[j][:n], al)
            m.u.eq(('eps', al, s[j], x), ('lim', j))                                # (6.4)
        pts = Z + H[j] + [s[j]]
        for t in combinations(pts, 3):
            m.safe_triple(al, *t)
        for i in J:                                                                 # i < chi
            for z in pts:
                if z != s[i]:
                    m.safe_E(al, z, s[i])
    m.close(order)
    u = m.u
    # (6.2)
    for i, j in combinations(idx, 2):
        assert u.same(('E', s[i], s[j]), ('a<', ('a*',), 'b'))
        assert u.same(('E', s[j], s[i]), ('a>', ('a*',), 'b'))
    # (6.3): color comun a*^<_b(b); hay >= 4 puntos, luego es 0
    for t in combinations(idx, 3):
        assert u.same(m.c(*[s[i] for i in t]), star('a<', 'b', 'b'))
    u.eq(star('a<', 'b', 'b'), 0)
    # v_j en T_b
    for j in J:
        u.eq(star('a<', 'b', f'v{j}'), 0); u.eq(star('a>', 'b', f'v{j}'), 0)
    # H_j homogeneo (de color ('lim', j)), y tiene >= 4 puntos: color 0
    for j in J:
        for t in combinations(H[j], 3):
            assert u.same(m.c(*t), ('lim', j)), t
        u.eq(('lim', j), 0)
    pts = [x for j in J for x in H[j]] + ['y']
    n = 0
    for t in combinations(pts, 3):
        assert u.same(m.c(*t), 0), ('terna sin color 0', t)
        n += 1
    print(f'6.2-6.4       : {nclusters} cumulos de {size} puntos e y: las {n} ternas valen 0   OK')
    # control negativo: el verificador no colapsa todo
    assert not u.same(0, ('Ev', ('a<', ('a*',), 'v0'), 'v1'))


if __name__ == '__main__':
    lemma_61_case_eps()
    lemma_61_case_eps_prime()
    section_62_64()
    section_62_64(6, 5)
