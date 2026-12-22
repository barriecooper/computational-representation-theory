"""Binary quadratic tests and constructive covers. Python 3.10+, no dependencies."""

from collections import Counter
from functools import cache
from itertools import combinations, product


def span(rows):
    result = {0}
    for row in rows:
        result |= {v ^ row for v in result}
    return frozenset(result)


def basis(rows):
    pivots = {}
    for v in rows:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return list(pivots.values())


pairs = list(combinations(range(6), 2))
quads = list(combinations(range(6), 4))
x, y, z, a, b, c = [1 << i for i in range(6)]


def wedge(l, r):
    return sum((((l >> i & r >> j) ^ (l >> j & r >> i)) & 1) << k
               for k, (i, j) in enumerate(pairs))


wedges = {wedge(l, r) for l, r in product(range(64), repeat=2)}
assert len(wedges) == 652


@cache
def full(t):
    q = {p: t >> k & 1 for k, p in enumerate(pairs)}
    return sum((q[i, j]*q[k, l] ^ q[i, k]*q[j, l] ^ q[i, l]*q[j, k]) << n
               for n, (i, j, k, l) in enumerate(quads))


def selected(t):
    def minor(i, j):
        return full(t) >> quads.index((i, j, 4, 5)) & 1
    return (minor(1, 2) | (minor(0, 3) ^ minor(1, 3)) << 1 |
            (minor(0, 1) ^ minor(0, 2) ^ minor(2, 3)) << 2)


def compare(T, s, Q):
    """Return codimensions for whole, separate and actual generation."""
    assert s in wedges - T
    E = T | {s ^ t for t in T}
    def polar(i, j):
        return Q(i ^ j) ^ Q(i) ^ Q(j)
    base = basis(T)
    J = span(polar(i, j) for i, j in combinations(base, 2))
    K = span([*basis(J), *(polar(i, s) for i in base)])
    whole = len(basis([*basis(K), *(Q(t) for t in base)])) - len(basis(K))
    separate = len(base) - len(basis(t for t in T if Q(t) in J or Q(t ^ s) in J))
    actual = len(base) + 1 - len(basis(E & wedges))
    assert 0 <= whole <= separate <= actual
    return whole, separate, actual


assert all(full(w) == 0 for w in wedges)
T = span([wedge(x, y ^ z), wedge(x ^ a, z), wedge(a, y),
          wedge(y, z) ^ wedge(x, a) ^ wedge(b, 15) ^ wedge(c, z ^ a),
          wedge(x, z) ^ wedge(x, a) ^ wedge(y, a) ^ wedge(b, x) ^ wedge(c, x ^ a)])
outside = wedges - T
assert len(outside) == 648
representatives = {min(s ^ t for t in T): s for s in sorted(outside)}
assert len(representatives) == 391
for Q in (selected, full):
    counts = Counter(compare(T, s, Q) for s in representatives.values())
    print(Q.__name__, counts, "bc", compare(T, wedge(b, c), Q))
    assert all(k[1] > 0 for k in counts)
    missed = sum(n for (whole, _, _), n in counts.items() if not whole)
    assert missed == (96 if Q is selected else 0)
    if Q is full:
        assert counts == {(2, 2, 2): 235, (1, 1, 1): 124, (1, 1, 2): 32}
assert compare(T, wedge(b, c), selected)[0] == 0

# Reconstruct the sixteen products on assignments independently of the formulas.
X, Y, Z, A, B, C = [sum(bool(t & u) << t for t in range(64)) for u in (x, y, z, a, b, c)]
prefix = [wedge(y, z), wedge(y, c), wedge(z, b)]
U = span(prefix)


def gate(i, j, r, s):
    return ((Y & Z) ^ X ^ i*Y ^ j*Z) & (
        (Y & C) ^ (Z & B) ^ A ^ (1-i)*B ^ (1-j)*C ^ r*Y ^ s*Z)


def extract(table):
    # Boolean Möbius transform on all input subsets.
    coeff = [table >> t & 1 for t in range(64)]
    for u in (x, y, z, a, b, c):
        for t in range(64):
            if t & u:
                coeff[t] ^= coeff[t ^ u]
    high = {t for t in range(64) if t.bit_count() > 2 and coeff[t]}
    assert high == {y | z | a, x | z | b, x | y | c}
    return sum(coeff[(1 << i) | (1 << j)] << k for k, (i, j) in enumerate(pairs))


bits = list(product(range(2), repeat=4))
values = [extract(gate(*p)) for p in bits]
diff = [min(v ^ values[0] ^ t for t in U) for v in values]
I = wedge(x, b) ^ wedge(y, a)
J = wedge(x, c) ^ wedge(z, a)
for d, (i, j, r, s) in zip(diff, bits):
    assert d == i*I ^ j*J ^ wedge(x, r*y ^ s*z)
assert len(set(diff)) == 16


def split(t):
    """Read the label part and the residual linear factor after x."""
    i, j = (t >> pairs.index(p) & 1 for p in [(0, 4), (0, 5)])
    offset = sum(1 << k for k in (1, 2) if t & wedge(x, 1 << k))
    assert t == i*I ^ j*J ^ wedge(x, offset)
    return i, j, offset


def cover(D):
    bank = basis(t for t in D if split(t)[:2] == (0, 0))
    labels = {split(t)[:2]: split(t)[2] for t in sorted(D)}
    if len(labels) == 2:
        (i, j), offset = next((k, v) for k, v in labels.items() if any(k))
        bank += [wedge(x, i*b ^ j*c ^ offset), wedge(i*y ^ j*z, a)]
    if len(labels) == 4:
        bank += [wedge(x ^ y ^ z, a), wedge(x ^ z, a ^ b ^ labels[1, 0]),
                 wedge(x ^ y, a ^ c ^ labels[0, 1])]
    assert set(bank) <= wedges and len(bank) <= len(basis(D)) + 1
    T = span(prefix + list(D))
    E = span(prefix + bank)
    assert T <= E and E == span(E & wedges)
    if E != T:
        s = next(w for w in bank if w not in T)
        assert compare(T, s, full) == (0, 0, 0)
    return len(bank)


# Order and multiplicity do not affect the final difference space.
spaces = {}
for mask in range(1, 1 << 16):
    points = [v for k, v in enumerate(diff) if mask >> k & 1]
    D = span(t ^ points[0] for t in points)
    if D not in spaces:
        spaces[D] = cover(D)
    assert spaces[D] <= len(points)
assert len(spaces) == 67
control = span(prefix + [I, J])
assert compare(control, wedge(x ^ y ^ z, a), full) == (0, 0, 0)
print("65535 nonempty subsets, 67 spaces, constructed bank sizes", Counter(spaces.values()))

# Explain full-system agreement here by checking common values directly.
def lift_counts(target, anchors):
    def polar(i, j):
        return full(i ^ j) ^ full(i) ^ full(j)

    cross_terms = span(polar(i, j) for i, j in combinations(target, 2))

    def reduce_value(value):
        return min(value ^ z for z in cross_terms)

    internal = {t: reduce_value(full(t)) for t in target}
    counts = Counter()
    for s in anchors:
        mixed = {t: reduce_value(polar(s, t)) for t in target}
        common = set(internal.values()) & set(mixed.values())
        simultaneous = {internal[t] for t in target if internal[t] == mixed[t]}
        assert simultaneous == common
        counts[len(common)] += 1
    return counts


lifts = lift_counts(T, representatives.values())
assert lifts == {1: 235, 2: 156}
print("full common image sizes with simultaneous lifts", lifts)
