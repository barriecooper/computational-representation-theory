"""Small independent checks for doubled graph actions. Run with Python and SymPy."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb

from sympy import I, S, diag, eye, zeros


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


def matched(r):
    """Dot's path control and the coupled chart. Column order is vertex order."""
    t = 2*r+2
    i, j = t-2, t-1
    path = [(n+n%2, n+1-n%2) for n in range(t-1)]
    target = path[:-2]+[(0, i-1), (i, j)]
    extra = path+[(0, j)]
    if r == 3:
        for graph in (path, target):
            forms = cubics(t, graph)
            counts = [hilbert(t, forms, q) for q in (3, 4, 5)]
            assert counts == [19, 25, 31]
            components = [set(c) for c in recover(t, forms) if len(c) > 1]
            if graph == target:
                components.append({7})
            degrees = sorted(sum(bool(x & y) for y in components if x != y)
                             for x in components)
            assert degrees == ([1, 1]+[2]*4 if graph == path else [0]+[2]*6)
            print("H3–5", counts, "intersection degrees", degrees)
    for graph in (path, target):
        incidence = zeros(t-1, t)
        for n, (a, b) in enumerate(graph):
            incidence[n, a], incidence[n, b] = 1, -1
        assert incidence.rank() == t-1-(graph == target)
        units = [integrate(t, graph, x) is not None for x in eye(t-1).tolist()]
        assert units == ([True]*(t-1) if graph == path else [False]*(t-2)+[True])
    shear = eye(t)
    shear[i, 0] = -1
    b = arrows(t, extra, [1]*t)
    for z in (1, -2, I):
        scale = eye(t)
        scale[i, i], scale[j, j] = z, S.One/z
        right = shear*scale
        # Second route. Start with the repaired cycle plus isolated i.
        # Give j an independent diagonal, then extract its offset at ji.
        edge = arrows(t, [(i, j)], [1])
        for d, *x in eye(t).tolist():
            a = d*eye(t)+arrows(t, target, x)
            offset = zeros(t)
            offset[j, j] = z*x[-1]
            before = a-x[-1]*edge+offset
            after = (eye(t)-edge/z)*before*(eye(t)+edge/z)
            assert (after-a-offset).expand() == zeros(t)
        for w in (1, I):
            frame = right.inv()*(eye(t)+b/w)
            inv = (eye(t)-b/w)*right
            assert (frame*inv).expand() == eye(t)
            for d, *x in eye(t).tolist():
                n = arrows(t, target, x)
                # Delete 05 and buy back its two identical copies as one pair.
                residual = target[:-2]+target[-1:]
                loads = x[:-2]+x[-1:]
                assert integrate(t, residual, loads) is not None
                assert arrows(t, residual, loads)+arrows(t, [target[-2]], [x[-2]]) == n
                p = integrate(t, path, x[:-2]+[-x[-2], 0])
                base = arrows(t, extra, [p[a, a]-p[c, c] for a, c in extra])*shear
                p[j, j] -= x[-1]/z**2
                # Finite chart minus its inner shear error equals the outer curve.
                out = frame*(d*eye(t)+w*p)*inv-w*right.inv()*p*right
                expect = d*eye(t)+n+z*arrows(t, [path[-2], (0, j)],
                                              [-x[-2], base[j, 0]])
                assert (out-expect).expand() == zeros(t)
    print("Coupled chart, deletion and potentials passed at", t, "vertices")


if __name__ == "__main__":
    matched(3)
    matched(4)
