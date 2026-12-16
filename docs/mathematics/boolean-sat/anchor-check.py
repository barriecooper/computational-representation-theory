"""One chronological six-input store. Bit v is the value on assignment v."""

from itertools import product
from functools import reduce
from operator import xor


def span(generators):
    result = {0}
    for g in generators:
        result |= {v ^ g for v in result}
    return result


variables = [sum(((v >> i) & 1) << v for v in range(64)) for i in range(6)]
x, y, z, a, b, c = variables
ones = (1 << 64) - 1


def normalize(t):
    """Remove the unique affine function agreeing at zero and the unit inputs."""
    if t & 1:
        t ^= ones
    return reduce(xor, (u for i, u in enumerate(variables) if t >> (1 << i) & 1), t)


linear = span(variables)
wedges = {normalize(u & v) for u in linear for v in linear}
quadratics = span(normalize(u & v) for u in variables for v in variables)
prefix = [y & z, y & c, z & b]
k = prefix[1] ^ prefix[2]
pairs = [(prefix[0] ^ x ^ (i & y) ^ (j & z),
          k ^ a ^ ((ones ^ i) & b) ^ ((ones ^ j) & c))
         for i, j in product((0, ones), repeat=2)]
high = [normalize(u & v) for u, v in pairs]
omega = (y & z & a) ^ (z & x & b) ^ (x & y & c)
assert all(t ^ omega in quadratics for t in high)


# Test the quartic symbol of l times omega by fourth differences at zero.
def quartic(t):
    return any(sum((t >> v) & 1 for v in range(64) if v | m == m) % 2
               for m in range(64) if m.bit_count() == 4)


assert all(quartic(l & omega) for l in linear - {0})
core = span(prefix + [t ^ high[0] for t in high[1:3]])
assert high[1] ^ high[0] == (x & c) ^ (z & a)
assert high[2] ^ high[0] == (x & b) ^ (y & a)
assert len(core) == 32 and core <= quadratics
assert span(core & wedges) == span(prefix)
assert high[3] ^ high[0] in core
assert core <= span(prefix + [(x ^ y ^ z) & a, (x ^ z) & (a ^ b), (x ^ y) & (a ^ c)])
anchors = None
for t, (u, v) in zip(high, pairs):
    candidates = {t ^ w ^ h for w in wedges for h in span([normalize(u), normalize(v)])}
    anchors = candidates if anchors is None else anchors & candidates
    print("remaining anchors modulo affine", len(anchors))
assert not anchors
