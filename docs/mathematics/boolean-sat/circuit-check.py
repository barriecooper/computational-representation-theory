"""Independent XOR/AND replay. Bit order x,y,z,a,b,c with x most significant."""
from itertools import product


class Wire:
    def __init__(self, bit, depth=0):
        self.bit = bit
        self.depth = depth

    def __xor__(self, other):
        return Wire(self.bit ^ other.bit, max(self.depth, other.depth))

    def __and__(self, other):
        gates.append(1 + max(self.depth, other.depth))
        return Wire(self.bit & other.bit, gates[-1])


def target(x, y, z, a, b, c):
    return (x*(y ^ z), (x ^ a)*z, a*y,
            y*z ^ x*a ^ b*(x ^ y ^ z ^ a) ^ c*(z ^ a) ^ z ^ a,
            x*z ^ x*a ^ y*a ^ b*x ^ c*(x ^ a) ^ x)


def circuit(flat, x, y, z, a, b, c):
    u, v, w = x & (y ^ z), (x ^ a) & z, a & y
    if flat:
        shared = (y ^ z) & (x ^ a)
        left = (x ^ y ^ b ^ c) & (z ^ a ^ b)
        right = (x ^ a ^ b) & (x ^ c)
        common = u ^ v ^ shared ^ (b & c)
        return u, v, w, common ^ left ^ z ^ a ^ b, common ^ right
    A, B = u ^ v ^ b, u ^ w ^ c
    anchor = A & B
    p = (A ^ z ^ a) & (B ^ x ^ y ^ z ^ a)
    r = (A ^ x ^ a) & (B ^ x)
    return u, v, w, p ^ anchor, r ^ anchor


gates = []
one = Wire(1)
zero = one ^ one
assert not gates and zero.bit == 0
s = one & one
dead = (s ^ s) & one
assert gates == [1, 2] and dead.bit == 0 and s.depth == 1
for flat, depths in [(False, [1]*3 + [2]*3), (True, [1]*7)]:
    for bits in product(range(2), repeat=6):
        gates.clear()
        outputs = circuit(flat, *map(Wire, bits))
        assert tuple(w.bit for w in outputs) == target(*bits), bits
        assert gates == depths
        assert [w.depth for w in outputs] == [1]*3 + [depths[-1]]*2
    print("64 inputs passed, AND count", len(gates), "depths", gates)


# Reviewer transcription in #423. Pairs are one-based input indices.
supports = ("12 13 14", "13 14 34", "12 13 23 24 34",
            "13 23 14 34 15 35 45 26 46", "13 23 14 15 25 45 46")


def transcribed(*x):
    return tuple(sum(x[int(i)-1]*x[int(j)-1] for i, j in row.split()) % 2
                 for row in supports)


def span(rows):
    values = [0]
    for row in rows:
        values += [v ^ row for v in values]
    return values


def polar_space(fn):
    # Pack truth tables of the 31 nonempty sums, then form six polar rows
    # by evaluating on basis pairs. Concatenate those six rows in 36 bits.
    columns = zip(*(fn(*bits) for bits in product(range(2), repeat=6)))
    tables = [sum(v << i for i, v in enumerate(col)) for col in columns]
    space = set()
    ranks = [0]*7
    for table in span(tables)[1:]:
        def value(x):
            return (table >> x) & 1
        basis = [1 << i for i in range(6)]
        rows = [sum((value(x ^ y) ^ value(x) ^ value(y) ^ value(0)) << j
                    for j, y in enumerate(basis)) for x in basis]
        space.add(sum(r << (6*i) for i, r in enumerate(rows)))
        ranks[len(set(span(rows))).bit_length()-1] += 1
    assert len(space) == 31 and 0 not in space
    return space, ranks


assert target(1, 0, 0, 0, 0, 0) != transcribed(1, 0, 0, 0, 0, 0)
crt, first = polar_space(target)
obuchi, second = polar_space(transcribed)
assert len(crt & obuchi) == 1
assert first == [0, 0, 3, 0, 20, 0, 8]
assert second == [0, 0, 3, 0, 16, 0, 12]
print("Shared nonzero tables", len(crt & obuchi), "rank histograms", first, second)
