"""Independent exact checks from the five registers. Run with Python 3.10+."""
from fractions import Fraction as F
from itertools import permutations, product


def reading(v, u):
    x, y, z = v
    assert x + y + z == 0
    a, b, c, d, e, f = u
    # Chronological product registers followed by the readout variation.
    p, q, r = x*x, y*y, z*z
    l, m = (p+q+r)*x, (p+q+r)*y
    return (a*(2*x+y) + b*(x+2*y) + c*(p-r) + d*(q-r)
            + e*(2*l+m) + f*(l+2*m))


def source(u):
    return sum(x*x + y*y + (x+y)**2 for x, y in zip(u[::2], u[1::2]))


def points(a, b):
    return list(permutations((0, 1, -1)))*a + list(permutations((0, 2, -2)))*b


basis = [tuple(int(i == j) for j in range(6)) for i in range(6)]
metric = [[(source([x+y for x, y in zip(u, w)]) - source(u) - source(w)) // 2
           for w in basis] for u in basis]


def gram(vs):
    rows = [[reading(v, u) for u in basis] for v in vs]
    return [[sum(row[i]*row[j] for row in rows) for j in range(6)] for i in range(6)]


def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det([row[:i] + row[i+1:] for row in a[1:]])
               for i, x in enumerate(a[0]) if x)


def shifted(g, t):
    return [[x-t*y for x, y in zip(row, m)] for row, m in zip(g, metric)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


opt = points(98, 13)
g = gram(opt)
assert len(opt) == 666 and det(metric) == 27
# Seven evaluations certify the full degree-six characteristic polynomial.
levels = [288, 612, 22932]
for t in [0, 1, 287, *levels, 23000]:
    assert det(shifted(g, t)) == 27 * ((288-t)*(612-t)*(22932-t))**2
for a, b, c, level in [(-6, 0, 1, 288), (0, 1, 0, 612), (1, 0, 6, 22932)]:
    for x, y in [(1, 0), (0, 1)]:
        u = [a*x, a*y, b*x, b*y, c*x, c*y]
        assert all(dot(row, u) == 0 for row in shifted(g, level))

weak = [-6, 0, 0, 0, 1, 0]
for a, b in [(1, 1), (97, 13)]:
    alt = points(a, b)
    assert det(gram(alt)) > 0
    assert sum(reading(v, weak)**2 for v in alt) < 288 * source(weak)
low = shifted(gram(points(97, 13)), 288)
assert low[0][1]*low[4][5] - low[0][5]*low[4][1] == -58752

# Test real chart points outside the offered ray, including the origin.
def tilted(x, y):
    return [-6*x, -6*y, 0, 0, x, y]


for x, y in product((F(j, 4) for j in range(-8, 9)), repeat=2):
    v = (x, y, -x-y)
    q = dot(v, v)
    if q <= 8:
        score = sum(F(reading(v, u)**2, 2*source(u))
                    for u in (tilted(1, -1), tilted(1, 1)))
        assert score == q*(q-6)**2 / 74
        assert F(16, 37)-score == (8-q)*(q-2)**2 / 74

# At radius 24, tolerance 1, two copies meet the total-ball floor.
# With coordinatewise bounds the adversary can erase either sign even twice.
assert 288 < 24**2 == 2*288
assert gram(opt*2) == [[2*z for z in row] for row in g]
assert source(weak) > 1 and max(abs(reading(v, weak)) for v in opt*2) <= 24
print('levels', levels, 'each twice; full rank at 2 and 110; box obstruction verified')
