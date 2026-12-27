"""Small independent checks for doubled graph actions. Run with Python and SymPy."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

from sympy import I, diag, eye, zeros


def cubics(t, edges):
    # Entries carry variable indices, 0 for the scalar. Enumerate nonzero
    # determinant terms by their occupied cells, collecting both matchings.
    cells = [(i, i, 0) for i in range(t)]
    cells += [(b, a, k) for k, (a, b) in enumerate(edges, 1)]
    cells += [(i+t, j+t, k) for i, j, k in cells]
    minors = defaultdict(Counter)
    for triple in combinations(sorted(cells), 3):
        rows, cols, mon = zip(*triple)
        if len(set(rows)) == len(set(cols)) == 3:
            sign = (-1)**sum(a > b for a, b in combinations(cols, 2))
            minors[rows, tuple(sorted(cols))][tuple(sorted(mon))] += sign
    return [{m: c for m, c in p.items() if c} for p in minors.values()]


def hilbert(t, forms, degree):
    pivots = {}
    for p, q in product(forms, product(range(t), repeat=degree-3)):
        row = {tuple(sorted(m+q)): Fraction(c) for m, c in p.items()}
        while row:
            k = min(row)
            if k not in pivots:
                pivots[k] = {m: c/row[k] for m, c in row.items()}
                break
            a = row[k]
            for m, c in pivots[k].items():
                row[m] = row.get(m, 0) - a*c
                if not row[m]:
                    del row[m]
    return comb(t+degree-1, degree) - len(pivots)


def recover(t, forms):
    # A coordinate line passes iff every restricted polynomial is zero.
    labels = range(1, t)
    cliques = []
    for size in reversed(range(1, t)):
        for subset in combinations(labels, size):
            s = set(subset)
            if not any(s <= c for c in cliques) and not any(
                    set(m) <= s for p in forms for m in p):
                cliques.append(s)
    for i in labels:
        cliques += [{i}] * (2-sum(i in c for c in cliques))
    assert len(cliques) <= t
    return cliques + [set() for _ in range(t-len(cliques))]


def integrate(t, edges, weights):
    p = {}
    for root in range(t):
        p.setdefault(root, 0)
        todo = [root]
        while todo:
            i = todo.pop()
            for (s, d), x in zip(edges, weights):
                if i in (s, d):
                    j, y = (d, p[i]-x) if i == s else (s, p[i]+x)
                    if j in p and p[j] != y:
                        return None
                    if j not in p:
                        p[j] = y
                        todo.append(j)
    return diag(*(p[i] for i in range(t)))


def arrows(t, edges, weights):
    a = zeros(t)
    for (s, d), x in zip(edges, weights):
        a[d, s] = x
    return a


def check(name, edges, cycle=False):
    t = len(edges)+1
    forms = cubics(t, edges)
    stars = [{i for i, e in enumerate(edges, 1) if v in e} for v in range(t)]
    assert sorted(map(sorted, recover(t, forms))) == sorted(map(sorted, stars))
    hs = [hilbert(t, forms, d) for d in (3, 4)]
    if name == "square":
        assert hs == [16, 25]
    else:
        for d, h in zip((3, 4), hs):
            assert h == (t if t <= 2 else t-1 + sum(
                comb(d+len(s)-1, d)-len(s) for s in stars if s))
    ones = [1]*(t-1)
    a = arrows(t, edges, ones)
    assert a*a == zeros(t) and (eye(t)+a).det() == 1
    if cycle:
        assert a.rank() == {"square": 1, "hexagon": 3}[name]
    split = list(edges)
    proj = eye(t)
    if cycle:
        src, dst = edges[0]
        split[0] = (t-1, dst)
        proj[t-1, t-1], proj[t-1, src] = 0, 1
    for x in [ones, *eye(t-1).tolist()]:
        p = integrate(t, edges, x)
        assert (p is None) == (cycle and x != ones)
        n, f = (arrows(t, g, x) for g in (edges, split))
        for z in (1, -2, I):
            for g, y, d in [(split, f, integrate(t, split, x)), (edges, n, p)]:
                if d is None:
                    assert g is edges and cycle
                    continue
                b = arrows(t, g, ones)
                u, v = eye(t)+b/z, eye(t)-b/z
                assert u*v == eye(t)
                w = 2*eye(t)+z*d
                target = 2*eye(t)+y+z*d
                assert (diag(u, u)*diag(w, w)*diag(v, v)).expand() == diag(target, target)
            r = proj + z*(eye(t)-proj)
            l = proj + (eye(t)-proj)/z
            assert (l*r).expand() == eye(t) and (l*f*r).expand() == (n+z*(f-n)).expand()
    print(name, "t =", t, "H3,H4 =", hs)


if __name__ == "__main__":
    check("point", [])
    check("edge", [(0, 1)])
    check("star", [(0, i) for i in range(1, 5)])
    check("path", [(0, 1), (2, 1), (2, 3), (4, 3)])
    check("branches", [(0, 1), (0, 2), (0, 3), (4, 1), (5, 1)])
    square = [(0, 1), (2, 1), (2, 3), (0, 3)]
    check("square", square, True)
    check("hexagon", square[:3]+[(4, 3), (4, 5), (0, 5)], True)
