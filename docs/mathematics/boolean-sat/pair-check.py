"""Independent finite checks for quadratic pairs. Coordinate one is the low bit."""
from itertools import combinations, permutations
from functools import cache


def span(rows):
    values = {0}
    for row in rows:
        values |= {row ^ v for v in values}
    return values


def polar(fn, n):
    basis = [1 << i for i in range(n)]
    return tuple(sum((fn(x ^ y) ^ fn(x) ^ fn(y) ^ fn(0)) << i
                     for i, x in enumerate(basis)) for y in basis)


def plus(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


@cache
def cost(rows):
    rank = len(span(rows)).bit_length() - 1
    assert rank % 2 == 0
    return rank // 2


def minimum(a, b):
    n = len(a)
    edges = list(combinations(range(n), 2))
    best = cost(a) + cost(b)
    for mask in range(1 << len(edges)):
        c = [0]*n
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                c[i] ^= 1 << j
                c[j] ^= 1 << i
        best = min(best, cost(tuple(c)) + cost(plus(a, c)) + cost(plus(b, c)))
    return best


def bits(x, n):
    return tuple(x >> i & 1 for i in range(n))


def block(x, j, banks=False):
    f = h = 0
    for i in range(j):
        a, b, c, d = bits(x >> (4*i), 4)
        f ^= a*c ^ b*d
        h ^= (a*c ^ (a ^ b)*(c ^ d)) if banks else (a*d ^ b*c ^ b*d)
    return f, h


for j in range(4):
    n = 4*j
    assert all(block(x, j) == block(x, j, True) for x in range(1 << n))
    f, h = [polar(lambda x: block(x, j)[i], n) for i in range(2)]
    assert polar(lambda x: block(x, j)[0] ^ (x & 1) ^ 1, n) == f
    assert [cost(q) for q in (f, h, plus(f, h))] == [2*j]*3
    if j == 1:
        for a, b in permutations((f, h, plus(f, h)), 2):
            assert minimum(a, b) == 3
        assert minimum(f, f) == minimum(f, (0,)*4) == 2
print("0–3 blocks, affine correction, six ordered bases and dependent pairs passed")

# A pencil for which the perimeter alone underestimates the parallel cost.
a, b = [polar(lambda x: (x & 1)*(x >> k & 1) ^ (x >> 1 & 1)*(x >> (k+1) & 1), 6)
        for k in (2, 4)]
assert list(map(cost, (a, b, plus(a, b)))) == [2, 2, 2]
assert minimum(a, b) == 4
print("32768 common tables, perimeter lower bound 3, optimum 4")

# f=12+34, g=12, h=g+(1+3)(2+4).
g = polar(lambda x: (x & 1)*(x >> 1 & 1), 4)
f = polar(lambda x: (x & 1)*(x >> 1 & 1) ^ (x >> 2 & 1)*(x >> 3 & 1), 4)
B = polar(lambda x: ((x ^ (x >> 2)) & 1)*(((x >> 1) ^ (x >> 3)) & 1), 4)
h = plus(g, B)
assert all(cost(q) == 2 for q in (f, h, plus(f, h)))
assert span(g) & span(B) == span(g) & span(plus(f, g)) == {0}
assert span(plus(f, g)) & span(B) == {0}
assert span(f) & span(B) == span(B) != {0}
print("Both image inclusions fail under disjointness alone by swapping f and f+g")

# Each old wire has degree at most two. Restrict the quartic to each
# hyperplane, eliminating one pivot bit, then recover its ANF by Mobius inversion.
def product(x):
    a, b, c, d, e, f, g, h = bits(x, 8)
    return (a*b ^ c*d)*(e*f ^ g*h)


for mask in range(1, 256):
    pivot = mask.bit_length() - 1
    table = []
    for u in range(128):
        x = u + ((u >> pivot) << pivot)
        x |= ((x & mask).bit_count() % 2) << pivot
        assert (x & mask).bit_count() % 2 == 0
        table.append(product(x))
    for i in range(7):
        for k in range(128):
            if k >> i & 1:
                table[k] ^= table[k ^ (1 << i)]
    assert max(k.bit_count() for k, c in enumerate(table) if c) == 4
print("All 255 linear hyperplanes retain degree four")
