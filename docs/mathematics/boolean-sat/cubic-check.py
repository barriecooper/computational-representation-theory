"""Binary cubic pencil controls. Run with assertions enabled."""
from collections import Counter
from itertools import combinations, product


def parity(x):
    return x.bit_count() & 1


def span(rows):
    points = [0]
    for r in rows:
        points += [r ^ x for x in points]
    return set(points)


def companion(y):
    # Multiply by X modulo X^3 + X + 1.
    return (y << 1) ^ (11 if y & 4 else 0)


def transpose(x):
    return sum(parity(x & companion(1 << i)) << i for i in range(3))


def turn(v):
    return transpose(v & 7) | companion(v >> 3) << 3


def dual(v):
    return companion(v & 7) | transpose(v >> 3) << 3


def target(v):
    x, y = v & 7, v >> 3
    return parity(x & y), parity(x & companion(y))


def polar(v, w, i):
    return target(v ^ w)[i] ^ target(v)[i] ^ target(w)[i]


def image(v, i):
    return sum(polar(v, 1 << k, i) << k for k in range(6))


def banks(x, y, masks):
    return tuple(sum(parity(x & a) * parity(y & b) for a, b in bank) % 2
                 for bank in masks)


def replay():
    # Each pair is a mask on x and a mask on y. Low triples come first.
    single = ([(1, 1)], [(2, 2), (4, 4)], [(4, 2), (3, 5)])
    double = ([(1, 17), (8, 8), (38, 2)], [(4, 6), (32, 34), (17, 16)],
              [(3, 21), (34, 18), (24, 40)])
    for v in range(64):
        g, l, r = banks(v & 7, v >> 3, single)
        assert (g ^ l, g ^ r) == target(v)
        assert dual(dual(dual(v))) == v ^ dual(v)
        assert turn(turn(turn(v))) == v ^ turn(v)
        assert dual(image(v, 0)) == image(v, 1)
        for w in range(64):
            assert parity(dual(v) & w) == parity(v & turn(w))
            assert polar(v, turn(w), 0) == polar(v, w, 1)
            g, l, r = banks((v & 7) | ((w & 7) << 3), (v >> 3) | (w & 56), double)
            assert (g ^ l, g ^ r) == tuple(a ^ b for a, b in zip(target(v), target(w)))
    for a, b in ((1, 0), (0, 1), (1, 1)):
        assert len(span(a * image(1 << k, 0) ^ b * image(1 << k, 1)
                        for k in range(6))) == 64
    assert sum(map(len, single)) == 5 and sum(map(len, double)) == 9
    print("64 single and 4096 double rows, ranks 6, costs 5 and 9")


def spaces(d):
    # Unique reduced row echelon basis, low coordinate first.
    for pivots in combinations(range(6), d):
        choices = [[(1 << i) | m for m in span(1 << j for j in range(i+1, 6)
                                               if j not in pivots)] for i in pivots]
        yield from product(*choices)


def sizes(rows):
    once = list(rows) + list(map(dual, rows))
    return len(span(once)), len(span(once + [dual(dual(r)) for r in rows]))


def geometry():
    counts = Counter()
    total = 0
    for d in range(7):
        for basis in spaces(d):
            total += 1
            if any(polar(v, w, i) for v, w in combinations(basis, 2) for i in range(2)):
                continue
            u = span(basis)
            a = [v for v in range(64) if not any(parity(v & w) for w in basis)]
            # Use a basis of the annihilator to keep span enumeration small.
            rows = []
            for v in a:
                if v not in span(rows):
                    rows.append(v)
            once, closed = sizes(rows)
            overlap = {image(v, 0) for v in u} & {image(v, 1) for v in u}
            e = {v for v in u if turn(v) in u}
            assert overlap == {image(v, 1) for v in e} and len(e) * once == 64
            assert (closed == 64) == (not any(v and turn(v) in e for v in e))
            if closed == 64:
                assert 3*d <= 6
                assert e & set(map(turn, e)) == {0}
                assert {image(v, 0) for v in e} <= set(map(dual, a))
                if d == 2:
                    assert set(a) & set(map(dual, a)) == {
                        image(v, 0) ^ image(w, 1) for v in e for w in u}
            counts[d, closed.bit_length()-1, len(e).bit_length()-1] += 1
    assert total == 2825
    assert counts == {(0, 6, 0): 1, (1, 6, 0): 63, (2, 6, 0): 84,
                      (2, 6, 1): 63, (3, 3, 3): 9}
    print("dimension, closure rank, overlap, count")
    for key in sorted(counts):
        print(*key, counts[key])


def selection():
    pairs = [(1, 8), (2, 16), (4, 32)]
    assert {sizes(c) for c in product(*pairs)} == {(8, 8), (32, 64)}
    dependent = pairs + [pairs[0], (0, 0), (3, 5)]
    assert any(sizes(c)[1] == 64 for c in product(*dependent))
    # Both half-blocks must be hit, yet three choices split 1+2 at best.
    assert sum(sizes(c)[1] == 64 for c in product(*pairs)) == 6
    # The selected third operand can be constant one. Pin the other one.
    for a, b in product(range(2), repeat=2):
        fibre = []
        for v in range(16):
            x, y, z, w = (v >> i & 1 for i in range(4))
            g, h = x*y, z*w
            if x == z == 0 and w == b:
                assert (a ^ x ^ h) == a
                fibre.append((g, h, (a ^ x ^ h)*(w ^ g)))
        assert fibre == [(0, 0, a*b)]*2
    print("first turn insufficient, dependent prescription and offset fallback checked")


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def twice(action, v):
    # Two consecutive six-bit columns. The high one starts at bit six.
    return action(v & 63) | (action(v >> 6) << 6)


def closed(rows):
    return rank(x for r in rows for x in
                (r, twice(dual, r), twice(dual, twice(dual, r))))


def extension():
    # Fix the first four lines, compare indexed completions and all
    # subset tests. The third case needs different picks at a repeated pair.
    prefix = ((1, 64), (2, 128), (4, 256), (8, 512))
    cases = [
        ((16, 32), (1024, 2048), (1, 1), (0, 0)),
        ((16, 32), (1, 2), (4, 8), (1088, 2048)),
        ((1, 64), (1, 64), (8, 512), (8, 512)),
        ((16, 32), (64, 512), (1024, 2048), (0, 0)),
    ]
    outcomes = Counter()
    for fixed in product(*prefix):
        assert rank(fixed) == 4 and closed(fixed) >= 6
        for pairs in cases:
            if pairs != cases[2]:
                assert rank([r for p in prefix+pairs for r in p]) == 12
            fails = set()
            for mask in range(16):
                retained = [r for i, pair in enumerate(pairs) if mask >> i & 1 for r in pair]
                q = 4-mask.bit_count()
                if closed(fixed+tuple(retained))+3*q < 12:
                    fails.add(q)
            possible = any(closed(fixed+c) == 12 for c in product(*pairs))
            assert possible == (not fails) and fails <= {0, 1}
            outcomes[tuple(sorted(fails))] += 1
    repeated = cases[2]
    assert sum(closed(c) == 12 for c in product(*repeated)) == 4
    assert all(closed((a, a, b, b)) < 12 for a in repeated[0] for b in repeated[2])
    assert outcomes == {(): 59, (0,): 1, (0, 1): 3, (1,): 1}
    print("omitted pair counts failing extension", sorted(outcomes.items()))


def grid():
    # No search over grids. Every line choice on this fixed independent
    # grid has a nonzero common radical, even on a translated slice.
    pairs = ((1, 64), (4, 256), (3, 192), (16, 1024))
    assert rank([r for pair in pairs for r in pair]) == 8
    offsets = ((0, 0), (1, 0), (0, 1), (1, 1))
    for a, b in offsets:
        for x, y in product(range(2), repeat=2):
            choices = (x == a, y == b, x ^ y == 1 ^ a ^ b)
            assert sum(choices) == (0 if (x ^ a)*(y ^ b) else 2)

    def value(v):
        # Pack the two target bits together.
        p, q = target(v & 63)
        r, s = target(v >> 6)
        return (p ^ r) | ((q ^ s) << 1)

    def swap(v):
        return ((v & 7) << 3) | (v >> 3)

    counts = Counter()
    for choice in product(range(3), repeat=4):
        rows = [(l, r, l ^ r)[c] for (l, r), c in zip(pairs, choice)]
        levels = [(a, b, 1 ^ a ^ b)[c] for (a, b), c in zip(offsets, choice)]
        a = span(rows)
        assert len(a) == 16
        # Row test via the explicit dual action and inverse first polar.
        overlap = {b for b in a if twice(dual, b) in a}
        predicted = {twice(swap, b) for b in overlap
                     if all(not parity(twice(swap, b) & r) for r in rows)}
        # Independently evaluate both truth tables on the affine slice.
        patch = [v for v in range(4096) if [parity(v & r) for r in rows] == levels]
        assert len(patch) == 256
        assert all(not ((parity(v & l) ^ i)*(parity(v & r) ^ j))
                   for v in patch for (l, r), (i, j) in zip(pairs, offsets))
        x = patch[0]
        directions = [v ^ x for v in patch]
        table = {v: value(v ^ x) for v in directions}
        radical = {v for v in directions if all(
            table[v ^ w] ^ table[v] ^ table[w] ^ table[0] == 0 for w in directions)}
        assert predicted == radical
        counts[len(overlap).bit_length()-1, len(radical).bit_length()-1] += 1
    assert counts == {(1, 1): 72, (3, 2): 6, (3, 3): 3}
    print("grid overlap and common radical dimensions", sorted(counts.items()))


def other_actions():
    def orbit_size(action, x):
        return len(span([x, action(x), action(action(x)), action(action(action(x)))]))

    def q(x):
        return (x >> 1) ^ (parity(x) << 1)

    def mixed(x):
        return q(x & 3) | (companion(x >> 2) << 2)

    def doubled(x):
        return (q(x & 3) ^ (x >> 2)) | (q(x >> 2) << 2)

    assert [orbit_size(mixed, x) for x in (1, 4)] == [4, 8]
    assert [orbit_size(doubled, x) for x in (1, 4)] == [4, 16]
    assert all(orbit_size(lambda y: y, x) == 2 for x in (1, 2))
    print("mixed degrees 2 and 3, repeated factor, and identity tested")


if __name__ == "__main__":
    replay()
    geometry()
    selection()
    extension()
    grid()
    other_actions()
