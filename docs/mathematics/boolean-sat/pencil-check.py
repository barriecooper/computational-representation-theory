"""Independent binary controls for the three-column decision. Run without -O."""
from itertools import combinations, product


def rank(vectors):
    basis = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def parity(x):
    return x.bit_count() & 1


def circuit(x, gates, outputs):
    # Wire masks include input bits, followed by immutable shared products.
    for i, (a, b) in enumerate(gates):
        assert max(a, b) < 1 << (12+i)
        x |= (parity(x & a) & parity(x & b)) << (12+i)
    return tuple(parity(x & r) for r in outputs)


def target(x):
    # Multiply (a+bw)(c+dw) modulo w²+w+1 by polynomial reduction.
    u = v = 0
    for _ in range(3):
        z = (x & 3) * (x >> 2 & 1) ^ ((x & 3) << 1) * (x >> 3 & 1)
        z ^= 7 if z & 4 else 0
        u ^= z & 1
        v ^= z >> 1
        x >>= 4
    return u, v


def polar(fn, n):
    pins = [1 << i for i in range(n)]
    return [sum((fn(x ^ y) ^ fn(x) ^ fn(y) ^ fn(0)) << i
                for i, x in enumerate(pins)) for y in pins]


def trial():
    gates = [(a << j, b << j) for j in (0, 4, 8) for a, b in ((1, 4), (2, 8), (3, 12))]
    outputs = [sum(mask << i for i in (12, 15, 18)) for mask in (3, 5)]
    assert len(gates) == 9
    for x in range(4096):
        assert circuit(x, gates, outputs) == target(x)
    a, b = (polar(lambda x: target(x)[i], 12) for i in range(2))
    assert [rank(rows) for rows in (a, b, [x ^ y for x, y in zip(a, b)])] == [12]*3
    print("4096 rows, nine ANDs, three polar ranks 12")


def selection():
    # Compare two pairings of eight raw rows in two columns.
    choices = list(product(*[(i, i+1) for i in (0, 2, 4, 6)]))
    good = 0
    for fixed in choices:
        free = [i for i in range(12) if i not in fixed]
        def restricted(x):
            return target(sum((x >> i & 1) << pin for i, pin in enumerate(free)))
        joint = rank(polar(lambda x: restricted(x)[0], 8) +
                     polar(lambda x: restricted(x)[1], 8))
        # Turn on covectors by swapping adjacent pins and adding the old odd pin.
        turns = [(2 if i % 2 == 0 else 3) << (i // 2 * 2) for i in fixed]
        independent = rank([1 << i for i in fixed] + turns) == 8
        if independent:
            assert joint == 8
        good += independent
    assert good == 16

    # Re-pair the same rows across halves so bad choices become possible.
    counts = {}
    for fixed in product((0, 2), (1, 3), (4, 6), (5, 7)):
        free = [i for i in range(12) if i not in fixed]
        def rewire(x):
            return target(sum((x >> i & 1) << pin for i, pin in enumerate(free)))
        joint = rank(polar(lambda x: rewire(x)[0], 8) +
                     polar(lambda x: rewire(x)[1], 8))
        counts[joint] = counts.get(joint, 0) + 1
    assert counts == {4: 4, 6: 8, 8: 4}
    print("full slices", good, "of 16, re-paired joint ranks", counts)


def cells():
    # Degree at most two on eight bits. Evaluate constant, singles and pairs
    # on the prefix zero region, then take the kernel dimension.
    terms = [0] + [1 << i for i in range(8)] + [(1 << i) | (1 << j)
                                               for i, j in combinations(range(8), 2)]
    points = [sum(v << (2*i) for i, v in enumerate(row))
              for row in product((0, 1, 2), repeat=4)]
    matrix = [sum((x & m == m) << i for i, m in enumerate(terms)) for x in points]
    assert len(terms) == 37 and len(points) == 81 and rank(matrix) == 33
    print("four hidden coefficients from 81 rows of 37 bits")


def boundaries():
    # Nonlocal quartic, cancellation and one fresh suffix product.
    for x in range(1024):
        a, b, c, d, e, f, g, h, i, j = [(x >> k) & 1 for k in range(10)]
        u, v = a*b ^ c*d, e*f ^ g*h
        anchor, offset = u*v, u*(v ^ 1)
        assert (anchor ^ offset ^ i*j, v) == (u ^ i*j, v)
    for x, y, z in product(range(2), repeat=3):
        p = x*y
        assert x*(p ^ z) == (p ^ x*z)
    def five(t):
        x, y, z, a, b, c = [(t >> i) & 1 for i in range(6)]
        u, v, w = x*(y ^ z), (x ^ a)*z, a*y
        r, s = u ^ v ^ b, u ^ w ^ c
        return u, v, w, r*s ^ (r ^ z ^ a)*(s ^ x ^ y ^ z ^ a), r*s ^ (r ^ x ^ a)*(s ^ x)
    assert rank(row for i in range(5) for row in polar(lambda x: five(x)[i], 6)) == 6
    print("1024 quartic cancellations, one missing direction, full six-bit tuple")


def alignment():
    # Each balanced phase is a spare bit plus three disjoint products.
    def phase(t):
        return (t & 1) ^ parity((t >> 1) & (t >> 2) & 0b10101)

    pairs = [(phase(x), phase(x >> 7)) for x in range(1 << 14)]
    for offset in (0, 1):
        value = sum((-1)**(a*b ^ offset*a) for a, b in pairs)
        assert abs(value) == len(pairs)//2
        old = [sum((-1)**((offset ^ i)*a ^ j*b) for a, b in pairs)
               for i, j in product(range(2), repeat=2)]
        assert [i for i, n in enumerate(old) if 2*abs(n) >= abs(value)] == [2*offset]
    print("disjoint half-correlation branches on 16384 rows")


if __name__ == "__main__":
    trial()
    selection()
    cells()
    boundaries()
    alignment()
