"""Exact controls for stable sharing. Run with python3 -B, no packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial

from overlap import block, rank


def det(a):
    if not a:
        return 1
    return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in a[1:]])
               for i, x in enumerate(a[0]) if x)


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def gcd(a, b):
    while b:
        while len(a) >= len(b):
            q = F(a[-1], b[-1])
            offset = len(a) - len(b)
            for i, x in enumerate(b):
                a[offset+i] -= q*x
            trim(a)
        a, b = b, a
    return a


def min_rank(spec):
    # One unknown appears at two positions. Every minor has degree at most two.
    samples = [spec(x) for x in (-1, 0, 1)]
    for d in range(4):
        g = []
        for rows, cols in product(combinations(range(4), d+1), repeat=2):
            lo, mid, hi = (det(block(m, rows, cols)) for m in samples)
            poly = trim([mid, F(hi-lo, 2), F(hi+lo, 2)-mid])
            g = gcd(g, poly)
            if len(g) == 1:
                break
        else:
            # Identically zero or a common complex root.
            return d
    return 4


def stars():
    moves = Counter()
    for a, b, c, d, e, f, g, h, i in product(range(2), repeat=9):
        def spec(x):
            return [[a,b,c,d], [b,e,f,g], [c,f,h,x], [d,g,x,i]]
        m = spec(0)
        joint = rank(m[:2])
        bags = [block(m, u, u) for u in ([0,1,2], [0,1,3])]
        local = max(map(rank, bags))
        forecast = max(rank(v) + 2*(joint-rank(v[:2])) for v in bags)
        actual = min_rank(spec)
        assert actual == forecast
        moves[actual > local, (actual+1)//2 > (local+1)//2] += 1
    assert moves == {(False, False): 428, (True, False): 48, (True, True): 36}
    print("512 stars by rank and price increase", dict(moves))


def interpolate(nodes):
    # Solve the Vandermonde system, independently of the product formula.
    k = len(nodes)
    a = [[F(x**j) for j in range(k)] + [F(i == 0)] for i, x in enumerate(nodes)]
    for j in range(k):
        pivot = a[j][j]
        a[j] = [u/pivot for u in a[j]]
        for i in range(k):
            if i != j:
                a[i] = [u-a[i][j]*v for u, v in zip(a[i], a[j])]
    return [r[-1] for r in a]


def expansion(m, k):
    n = len(m)
    total = 0
    for flags in product((0, 1), repeat=n):
        rows = [row if flags[i] else [-x if j > i else 0 for j, x in enumerate(row)]
                for i, row in enumerate(m)]
        term = det(rows)
        assert not term or sum(flags) <= k
        total += term
    assert total == 1


def cyclic():
    cases = 0
    for n in range(2, 16):
        for k in range(1, n):
            rows = [interpolate([(i+s) % n for s in range(k)]) for i in range(n)]
            w = [[sum(c*j**a for a, c in enumerate(row)) for j in range(n)] for row in rows]
            C = max(abs(x) for row in w for x in row)
            for t in (F(1,2), F(1,8), F(1,32)):
                m = [[w[i][j]*t**(j-i) for j in range(n)] for i in range(n)]
                assert rank(m) == k and all(m[i][i] == 1 for i in range(n))
                pairs = list(combinations(range(n), 2))
                err = max(abs(m[i][j]) for i, j in pairs)
                cap = max(abs(m[j][i]) for i, j in pairs)
                assert err <= C*t**k and cap*t**(n-k) <= C
                assert 1 <= 2**n * factorial(n) * max(1, cap)**k * err**(n-k)
                if k == 1:
                    assert cap * err**(n-1) == 1
                if n <= 6:
                    expansion(m, k)
                if (n, k, t) == (3, 2, F(1,2)):
                    assert (err, cap) == (F(1,4), 4)
                    assert cap*F(1,16) <= err and err**2*4 < 1
                    print("60-reading decision", m, "error", err, "cap", cap)
                cases += 1
    print(cases, "cyclic tables, including 45 full row expansions")


def observations():
    # In Q[z]/(1+z+...+z^4), z is a primitive fifth root.
    for degree in range(8):
        counts = [0]*5
        for s in range(5):
            counts[(degree-2)*s % 5] += 1
        assert [x-counts[4] for x in counts[:4]] == [5*int(degree in (2, 7)), 0, 0, 0]
    assert all(t**2-t**4 == 0 for t in (-1, 1))
    for t in (F(1,10), F(1,1000)):
        # Polar matrix of two scaled squares, with the same mixed identity.
        a = [[t*t,0,1,0], [0,t*t,0,1], [1,0,1/t**2,0], [0,1,0,1/t**2]]
        assert rank(a) == 2 and rank(block(a, [0,1], [2,3])) == 2
    print("phase recovery, alias and relaxed hub controls passed")


if __name__ == "__main__":
    stars()
    cyclic()
    observations()
