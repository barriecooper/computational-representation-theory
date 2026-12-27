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
