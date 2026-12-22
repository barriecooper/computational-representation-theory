"""Replay one five-bit plane, with all representatives and all Pfaffians."""
from collections import Counter
from itertools import combinations, product


def span(generators):
    space = {0}
    for g in generators:
        space |= {t ^ g for t in space}
    return frozenset(space)


pairs = list(combinations(range(5), 2))


def entries(f):
    # Polarise a Boolean readout on the coordinate unit vectors.
    e = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    return sum(((f(e[i]) ^ f(e[j]) ^ f(tuple(a ^ b for a, b in zip(e[i], e[j])))
                 ^ f((0,)*5)) & 1) << k for k, (i, j) in enumerate(pairs))


def pf(t):
    p = {ij: t >> k & 1 for k, ij in enumerate(pairs)}
    return sum((p[i, j]*p[k, l] ^ p[i, k]*p[j, l] ^ p[i, l]*p[j, k]) << n
               for n, (i, j, k, l) in enumerate(combinations(range(5), 4)))


def dot(x, l):
    return sum(a*b for a, b in zip(x, l)) % 2


def wedge(l, r):
    return entries(lambda x: dot(x, l)*dot(x, r))


u = entries(lambda x: x[0]*x[4] ^ x[1]*x[3] ^ x[2]*x[3])
v = entries(lambda x: x[0]*x[2] ^ x[0]*x[4] ^ x[3]*x[4])
s = entries(lambda x: x[0]*x[1])
w = entries(lambda x: (x[0] ^ x[3])*x[4])
forms = list(product(range(2), repeat=5))
wedges = {wedge(l, r) for l, r in product(forms, repeat=2)}
assert len(wedges) == 156 and all(pf(t) == 0 for t in wedges)
T = span([u, v])
assert len(T) == 4 and T & wedges == {0}
assert [pf(t) for t in [u, v, u ^ v, s, s ^ u, s ^ v, s ^ u ^ v]] == [12, 8, 9, 0, 13, 12, 12]
assert {w, w ^ u, w ^ v} <= wedges
assert span([u, v, s]) & wedges == {0, s}


def cross(E):
    return span(pf(i ^ j) ^ pf(i) ^ pf(j) for i, j in product(E, repeat=2))


def codim(E, S):
    assert S <= E
    return len(E).bit_length() - len(S).bit_length()


J = cross(T)
assert J == {0, 13}
groups = {}
for z in wedges - T:
    E = T | {t ^ z for t in T}
    K = cross(E)
    whole = {t for t in T if pf(t) in K}
    separate = span(t for t in T if pf(t) in J or pf(t ^ z) in J)
    actual = span(E & wedges)
    assert actual & T <= separate <= whole
    data = whole, separate, actual
    assert groups.setdefault(E, data) == data
hist = Counter((codim(T, h), codim(T, j), codim(E, g))
               for E, (h, j, g) in groups.items())
assert hist == {(2, 2, 2): 89, (1, 1, 1): 24, (0, 1, 2): 6, (1, 2, 2): 6, (0, 0, 0): 2}
assert groups[span([u, v, s])] == (T, span([u]), span([s]))
assert groups[span([u, v, w])][:2] == (T, T)
print(len(wedges - T), "outside wedges,", len(groups), "extensions", hist)
