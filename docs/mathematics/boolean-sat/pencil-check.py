"""Independent binary controls for the column decisions. Run without -O."""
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


def circuit(x, gates, outputs, n):
    # Wire masks include input bits, followed by immutable shared products.
    for i, (a, b) in enumerate(gates):
        assert max(a, b) < 1 << (n+i)
        x |= (parity(x & a) & parity(x & b)) << (n+i)
    return tuple(parity(x & r) for r in outputs)


def target(x, j=3):
    # Multiply (a+bw)(c+dw) modulo w²+w+1 by polynomial reduction.
    u = v = 0
    for _ in range(j):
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


def trial(j):
    n = 4*j
    gates = [(a << i, b << i) for i in range(0, n, 4)
             for a, b in ((1, 4), (2, 8), (3, 12))]
    outputs = [sum(mask << i for i in range(n, n+3*j, 3)) for mask in (3, 5)]
    assert len(gates) == 3*j
    for x in range(1 << n):
        assert circuit(x, gates, outputs, n) == target(x, j)
    a, b = (polar(lambda x: target(x, j)[i], n) for i in range(2))
    assert [rank(rows) for rows in (a, b, [x ^ y for x, y in zip(a, b)])] == [n]*3
    print(1 << n, "rows,", len(gates), "ANDs, three polar ranks", n)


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


def span(rows):
    points = {0}
    for v in rows:
        points |= {x ^ v for x in points}
    return points


def turn(x):
    # Dual action on two adjacent binary pairs.
    even, odd = x & 5, (x >> 1) & 5
    return odd | ((even ^ odd) << 1)


def spanning_choice():
    # Every ordered binary basis on four bits, regrouped with two extra
    # dependent rows. Compare elimination with explicit subset sums.
    total = failures = 0
    for a, b, c, d in product(range(1, 16), repeat=4):
        if rank([a, b, c, d]) != 4:
            continue
        total += 1
        pairs = ((a, b), (c, a), (d, b ^ c))
        found = False
        for v in product(*pairs):
            rows = list(v) + list(map(turn, v))
            ok = rank(rows) == 4
            assert ok == (len(span(rows)) == 16)
            found |= ok
            failures += not ok
        assert found
    assert total == 20160 and failures
    print(total, "dependent lists,", failures, "nonspanning choices")


def geometry():
    # All subspaces on one column, including non-isotropic ones.
    spaces = {frozenset([0])}
    for x in range(1, 16):
        spaces |= {U | frozenset(u ^ x for u in U) for U in spaces}
    assert len(spaces) == 67
    joint, witness, tight = {}, 0, 0
    for U in spaces:
        A = {l for l in range(16) if all(not parity(x & l) for x in U)}
        JA = {turn(l) for l in A}
        assert len(A)*len(U) == 16
        assert len(A & JA)*len(span(A | JA)) == len(A)**2
        # Compute the polars from the field evaluator, not from J.
        def images(x):
            return tuple(sum((target(x ^ p, 1)[i] ^ target(x, 1)[i] ^ target(p, 1)[i])
                             << k for k, p in enumerate((1, 2, 4, 8))) for i in range(2))
        pairs = [images(x) for x in U]
        assert all(turn(u) == v for u, v in pairs)
        radical = sum(u in A and v in A for u, v in pairs)
        tests = [sum(parity(x & l) << k for k, x in enumerate(sorted(U)))
                 for row in pairs for l in row]
        assert radical << rank(tests) == len(U)
        joint[radical] = joint.get(radical, 0) + 1
        left, right = map(set, zip(*pairs))
        if len(span(A | JA)) == 16:
            assert left & right == {0}
            if radical == len(U):
                assert left | right <= A & JA
                assert len(U)**4 <= 16
                tight += len(U) == 2
        elif radical == len(U) and len(U) == 4:
            witness += 1
    assert witness and tight
    print("67 subspaces by radical size", joint, "tight lines", tight,
          "isotropic planes without spanning", witness)


def offset():
    # x0*x1, x2*x3, (1+x0+g2)*(x3+g1). Prescribe x0, x2, x0.
    # The last selected bit is forced to one. No simultaneous zero level.
    def operands(x):
        a, b, c, d = [(x >> i) & 1 for i in range(4)]
        return [(a, b), (c, d), (1 ^ a ^ (c & d), d ^ (a & b))]
    rows = (1, 4, 1)
    assert rank(list(rows)+list(map(turn, rows))) == 4
    D = list(range(16))
    for i, row in enumerate(rows):
        old = len(D)
        side = int(all(operands(x)[i][0] for x in D))
        D = [x for x in D if operands(x)[i][side] == 0]
        assert len(D)*2 >= old
        assert len({parity(row & x) for x in D}) == 1
        assert all(not (a & b) for x in D for a, b in operands(x)[:i+1])
    assert D == [0, 2] and side == 1
    print("forced one on the third gate, surviving inputs", D)


if __name__ == "__main__":
    trial(3)
    trial(4)
    selection()
    cells()
    boundaries()
    alignment()
    spanning_choice()
    geometry()
    offset()
