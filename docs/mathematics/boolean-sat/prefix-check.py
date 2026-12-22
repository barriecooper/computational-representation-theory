"""Six-input prefix comparison. Run with assertions enabled on Python 3."""
from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions required")


def span(rows):
    result = {0}
    for row in rows:
        result |= {w ^ row for w in result}
    return result


# Truth table bit i is the value at assignment i. A mask with k bits
# indexes a k-fold Boolean difference at zero (the ANF coefficient).
inputs = [sum(((i >> j) & 1) << i for i in range(64)) for j in range(6)]
x, y, z, a, b, c = inputs


def anf(table):
    result = 0
    for mask in range(64):
        parity = sum((table >> i) & 1 for i in range(64) if i | mask == mask) % 2
        result |= parity << mask
    return result


degree_two = sum(1 << i for i in range(64) if i.bit_count() == 2)
higher = sum(1 << i for i in range(64) if i.bit_count() > 2)


def quad(table):
    coefficients = anf(table)
    assert not coefficients & higher
    return coefficients & degree_two


linear = span(inputs)
wedges = {quad(u & v) for u in linear for v in linear}
assert len(wedges) == 652

# The cubic control, including the two optional second-operand bits.
old = [y & z, y & c, z & b]
old_space = span(map(quad, old))
products = []
for i, j in product(range(2), repeat=2):
    f = old[0] ^ i*y ^ j*z ^ x
    g = old[1] ^ old[2] ^ a ^ (1-i)*b ^ (1-j)*c
    assert quad(f) in old_space and quad(g) in old_space
    products.append(f & g)
    for r, s in product(range(2), repeat=2):
        delta = products[-1] ^ (f & (g ^ r*y ^ s*z))
        assert quad(delta ^ r*(x & y) ^ s*(x & z)) in old_space
old_target = span([*old_space, *(quad(p ^ products[0]) for p in products[1:3])])
replacement = [(x ^ y ^ z) & a, (x ^ z) & (a ^ b), (x ^ y) & (a ^ c)]
assert len(old_target) == 32 and old_target <= span(map(quad, old + replacement))


def offsets(H, K):
    """Zero constants, all ordered linear offsets on the four support inputs."""
    ref = (H ^ b) & (K ^ c)
    assert anf(ref) & (1 << 15)
    result = {}
    for l, m in product(sorted(span(inputs[:4])), repeat=2):
        diff = anf(ref ^ ((H ^ b ^ l) & (K ^ c ^ m)))
        if not diff & higher:
            result[l, m] = diff & degree_two
    assert len(result) == 16
    return result


def anchors(space, differences):
    allowed = {w ^ u for w in wedges for u in space}
    candidates = allowed.copy()
    for d in differences:
        candidates &= {w ^ d for w in allowed}
    return len(candidates)


split = [x & y, z & a]
split_space = span(map(quad, split))
control = offsets(*split)
for (l, m), d in control.items():
    assert l in span([z, a]) and m in span([x, y])
    assert d ^ quad((b ^ l) & (c ^ m)) ^ quad(b & c) in split_space
assert anchors(split_space, control.values()) == 64

prefix = [x & (y ^ z), (x ^ a) & z, a & y]
U = span(map(quad, prefix))
H, K = prefix[0] ^ prefix[1], prefix[0] ^ prefix[2]
assert span([quad(H), quad(K)]) & wedges == {0}
legal = offsets(H, K)
assert anchors(U, legal.values()) == 0
print("legal offsets, translated wedge choices (split / nonsplit): 16 64 / 16 0")


def project(v):
    return min(v ^ u for u in U)


projected = {project(w) for w in wedges}


def fits(demand):
    # For independent differences there is at most one spare dimension.
    if demand <= span(demand & projected):
        return True
    return any(demand <= span(projected & span([*demand, w]))
               for w in projected - demand)


choices = list(legal)[1:]
assert all(fits(span([project(legal[key])])) for key in choices)
for index, pair in enumerate(combinations(choices, 2), 1):
    D = span(project(legal[key]) for key in pair)
    if not fits(D):
        break
assert index == 3 and pair == ((z ^ a, x ^ y ^ z ^ a), (x ^ a, x))
assert len(D) == 4 and D & projected == {0}
assert Counter(len(projected & {w ^ d for d in D}) for w in projected) == {1: 268, 2: 248}
print("15 pairs pass, first failure at triple", index)

# Independent of projected search, rebuild the outputs from actual ANDs.
registers = []
for l, m in [(0, 0), *pair]:
    f, g = H ^ b ^ l, K ^ c ^ m
    assert quad(f) in U and quad(g) in U
    registers.append(f & g)
outputs = prefix + [p ^ registers[0] for p in registers[1:]]
T = span(map(quad, outputs))
assert len(T) == 32 and T & wedges == set(map(quad, prefix)) | {0}
counts = Counter()
for w in wedges - T:
    extension = T | {v ^ w for v in T}
    counts[len(span(extension & wedges))] += 1
assert counts == {16: 376, 32: 272}
upper = prefix + [(y ^ z) & (x ^ a), (x ^ y ^ b ^ c) & (z ^ a ^ b),
                  (x ^ a ^ b) & (x ^ c), b & c]
assert T <= span(map(quad, upper))
print("outside wedge counts by generated size", counts, "seven-gate cover verified")
