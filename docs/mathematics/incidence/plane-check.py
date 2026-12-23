"""Exact orbit designs over Q[omega], omega² + omega + 1 = 0."""
from fractions import Fraction
from itertools import permutations


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i, pivot in basis.items():
            v = [a - v[i]*b for a, b in zip(v, pivot)]
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            basis[j] = [x/v[j] for x in v]
    return len(basis)


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def design(*seeds):
    points = {p for seed in seeds for p in permutations(seed)}
    rows = []
    for p in points:
        squares = [mul(x, x) for x in p]
        q = tuple(map(sum, zip(*squares)))
        row = []
        for f in (p, squares, [mul(q, x) for x in p]):
            for x in f[:2]:
                a, b = (u-v for u, v in zip(x, f[2]))
                row.append((a, -b, b, a-b))
        # Expand each field entry as its rational multiplication matrix.
        for i in (0, 2):
            rows.append([n for block in row for n in block[i:i+2]])
    r = rank(rows)
    assert r % 2 == 0
    return len(points), r//2


def point(x, y):
    return (x, 0), (y, 0), (-x-y, 0)


a, b, c = point(1, 2), point(-1, -2), point(0, 1)
p, q, r = [point(i, i) for i in (1, 2, 3)]
iso = ((1, 0), (0, 1), (-1, -1))
zero = point(0, 0)
for seeds, expected in [
        ((a,), (6, 4)), ((b,), (6, 4)), ((c,), (6, 4)),
        ((a, b), (12, 4)), ((a, c), (12, 6)), ((p,), (3, 2)),
        ((p, q, p), (6, 4)), ((p, q, r), (9, 6)), ((a, p), (9, 6)),
        ((zero,), (1, 0)), ((iso,), (6, 4)), ((iso, zero), (7, 4)),
        ((iso, p), (9, 6))]:
    actual = design(*seeds)
    print(actual)
    assert actual == expected
