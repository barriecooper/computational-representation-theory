"""Targeted one-spare tests, with no symmetry pruning or orbit claims.

Run under Python 3.10+ with assertions enabled. Bit x of a table is its
value at binary input x. Constants are omitted and linear terms reduced.
"""
from collections import Counter
from itertools import combinations


def extend(space, f):
    return space.union(x ^ f for x in space)


def span(rows):
    space = frozenset({0})
    for row in rows:
        space = extend(space, row)
    return space


def check(n, outputs, cover, expected, pivot=None):
    bits = range(1 << n)
    x = [sum(((j >> i) & 1) << j for j in bits) for i in range(n)]
    linear = span(x)
    # Table of the linear part for functions vanishing at zero.
    lookup = {sum((v >> (1 << i) & 1) << i for i in range(n)): v for v in linear}

    def reduce_table(v):
        return v ^ lookup[sum((v >> (1 << i) & 1) << i for i in range(n))]

    def products(space):
        wires = [a ^ b for a in linear for b in space]
        return {reduce_table(a & b) for a, b in combinations(wires, 2)}

    wedges = products({0})
    target = span(outputs(x))
    supplied = cover(x)
    assert set(supplied) <= wedges and target <= span(supplied)
    internal = span(wedges & target)
    assert len(target) == 8 and len(internal) == 2
    parallel = 5
    for w in wedges - target:
        bigger = extend(target, w)
        if span(bigger & wedges) == bigger:
            parallel = 4
            break
    assert len(supplied) == parallel == expected

    # An ANF coefficient of degree >=3 is detected by the subset transform.
    def high(v):
        coefficients = [(v >> j) & 1 for j in bits]
        for i in range(n):
            for j in bits:
                if j & (1 << i):
                    coefficients[j] ^= coefficients[j ^ (1 << i)]
        return any(c and j.bit_count() >= 3 for j, c in enumerate(coefficients))

    first = products(internal)
    candidates = {min(p ^ a for a in target) for p in first if high(p)}
    if pivot:
        f, g = pivot(x)
        assert reduce_table(f) in internal and reduce_table(g) in internal
        selected = min(reduce_table(f & g) ^ a for a in target)
        assert selected in candidates
    counts = Counter()
    cache = {internal: first}
    for extra in candidates:
        final = extend(target, extra)
        store = internal
        while True:
            # The quadratic intersection is exactly target in the final
            # space. The pivot representative is never granted as a wire.
            core = store & target
            if core not in cache:
                cache[core] = products(core)
            following = store
            for p in final & cache[core]:
                following = extend(following, p)
            if following == store:
                break
            store = following
        counts[len(store).bit_length() - 1] += 1
        if pivot and extra == selected:
            assert store == final
    assert bool(counts[4]) == bool(pivot)
    print("p =", parallel, "candidates", len(candidates), "closure", sorted(counts.items()))


def edges(indices):
    return lambda x: [x[i-1] & x[j-1] for i, j in indices]


def cancellation(x):
    a, b, c, d, e, f = x
    z = a & b
    t = (z ^ d) & c
    r = (z ^ e) & (c ^ a)
    s = (z ^ f) & (c ^ b)
    # The true cancellation readouts have no linear terms.
    return [z, t ^ r, t ^ s]


def check_cubic_anchor():
    """Test the common lift identity for the fixed cubic x1*x2*x3 on four bits."""
    x = [sum((j >> i & 1) << j for j in range(16)) for i in range(4)]
    anchor = x[0] & x[1] & x[2]
    linear = span(x)
    quadratic = span(list(x) + [a & b for a, b in combinations(x, 2)])
    flat = {(a & b) ^ c for a in linear for b in linear for c in linear}
    hits = 0
    for a, b in combinations(quadratic, 2):
        q = (a & b) ^ anchor
        if q in quadratic:
            hits += 1
            assert any((q ^ u) in flat for u in (0, a, b, a ^ b))
    assert hits
    print("four-input products with fixed cubic residue", hits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check(6, lambda x: [x[0] & x[1], x[0] & x[4] ^ x[1] & x[5],
                        x[0] & x[3] ^ x[1] & x[4] ^ x[2] & x[5]],
          lambda x: [x[0] & x[1], x[1] & (x[4] ^ x[5]), (x[0] ^ x[1]) & x[4],
                     x[0] & x[3], (x[1] ^ x[2]) & x[5]], 5)
    check(6, lambda x: [x[0] & x[1], x[0] & x[2] ^ x[1] & x[3],
                        x[0] & x[4] ^ x[1] & x[5]],
          edges([(1, 2), (1, 3), (2, 4), (1, 5), (2, 6)]), 5)
    check(6, cancellation, lambda x: [x[0] & x[1], x[2] & x[3],
          x[4] & (x[2] ^ x[0]), x[5] & (x[2] ^ x[1])], 4,
          lambda x: (x[0] & x[1] ^ x[3], x[2]))
    check_cubic_anchor()
