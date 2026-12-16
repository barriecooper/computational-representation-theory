"""Exhaustive sequential versus parallel comparison on five binary inputs.

Run with Python 3.10+ without -O. See quadratic-sharing.md for the proof
of completeness. All spaces are represented by reduced binary row bases.
"""
from collections import Counter
from itertools import combinations, permutations

PAIRS = list(combinations(range(4), 2)) + [(i, 4) for i in range(4)]


def reduce_row(rows, x):
    for b in rows:
        x = min(x, x ^ b)
    return x


def extend(rows, x):
    x = reduce_row(rows, x)
    if not x:
        return rows
    return tuple(sorted([min(b, b ^ x) for b in rows] + [x], reverse=True))


def basis(vectors):
    rows = ()
    for v in vectors:
        rows = extend(rows, v)
    return rows


def vectors(rows):
    result = [0]
    for b in rows:
        result += [x ^ b for x in result]
    return result


def spaces(n):
    layer = {()}
    while layer:
        yield from sorted(layer)
        layer = {extend(rows, x) for rows in layer for x in range(1, 1 << n)
                 if reduce_row(rows, x)}


def wedge(x, y):
    return sum((((x >> i & y >> j) ^ (x >> j & y >> i)) & 1) << k
               for k, (i, j) in enumerate(PAIRS))


WEDGES = {wedge(x, y) for x in range(32) for y in range(32)}


def transvections(n):
    for i, j in permutations(range(n), 2):
        images = [1 << k for k in range(n)]
        images[i] ^= 1 << j
        yield vectors([wedge(images[a], images[b]) for a, b in PAIRS if b < n])


def orbit(rows, actions):
    queue = [rows]
    seen = {rows}
    for space in queue:
        for op in actions:
            other = basis(op[x] for x in space)
            if other not in seen:
                seen.add(other)
                queue.append(other)
    return seen


def projections():
    actions = list(transvections(4))
    seen = set()
    for rows in spaces(6):
        if rows not in seen:
            block = orbit(rows, actions)
            assert seen.isdisjoint(block)
            seen.update(block)
            yield rows, len(block)
    assert len(seen) == 2825


def contract(b, t):
    result = 0
    for k, (i, j) in enumerate(PAIRS[:6]):
        if b >> k & 1:
            result ^= ((t >> i & 1) << j) ^ ((t >> j & 1) << i)
    return result


def candidates(image, kernel):
    # Each four-bit block is a value of the graph map modulo the kernel.
    shifts = basis(sum(reduce_row(kernel, contract(b, 1 << i)) << (4*j)
                       for j, b in enumerate(image)) for i in range(4))
    pivots = {x.bit_length() - 1 for x in shifts}
    free = [j for j in range(4 * len(image))
            if reduce_row(kernel, 1 << (j % 4)) == 1 << (j % 4) and j not in pivots]
    assert len(free) + len(shifts) == len(image) * (4 - len(kernel))
    for bits in range(1 << len(free)):
        graph = sum((bits >> i & 1) << j for i, j in enumerate(free))
        rows = tuple(k << 6 for k in kernel) + tuple(
            b ^ (((graph >> (4*j)) & 15) << 6) for j, b in enumerate(image))
        yield rows, 1 << len(shifts)


def one_extra(space, internal):
    # The outside coset contributes w+a exactly when w+a is a wedge.
    for w in WEDGES:
        if not reduce_row(internal, w):
            continue
        rows = internal
        for a in space:
            if a ^ w in WEDGES:
                rows = extend(rows, a)
                if 1 << len(rows) == len(space):
                    return True
    return False


def excess(space, internal):
    if 1 << len(internal) == len(space):
        return 0
    if one_extra(space, internal):
        return 1
    for w in WEDGES:
        if w not in space:
            larger = space + [x ^ w for x in space]
            if one_extra(larger, basis(a for a in larger if a in WEDGES)):
                return 2
    raise AssertionError(space)


def chronological(rows):
    # Registers are 32-bit truth tables with the linear part reduced out.
    inputs = [sum((x >> i & 1) << x for x in range(32)) for i in range(5)]
    linear = basis(inputs)
    edges = vectors([reduce_row(linear, inputs[i] & inputs[j]) for i, j in PAIRS])
    target = basis(edges[b] for b in rows)
    initial = basis(edges[b] for b in vectors(rows) if b in WEDGES)
    assert len(target) == 4 and len(initial) == 1

    def products(store):
        wires = vectors(inputs + list(store))
        return {reduce_row(linear, a & b) for a, b in combinations(wires, 2)}

    quadratic = set(edges)
    extras = {reduce_row(target, t) for t in products(initial) if t not in quadratic}
    dimensions = Counter()
    for extra in extras:
        ambient = vectors(extend(target, extra))
        # Start afresh. Reducing extra modulo target does not make it available.
        current = initial
        while True:
            possible = products(current)
            following = basis(list(current) + [a for a in ambient if a in possible])
            if following == current:
                break
            current = following
        assert len(current) < 5
        dimensions[len(current)] += 1
    print("chronological closure dimensions", sorted(dimensions.items()))
    assert dimensions == {2: 28, 3: 168}


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(WEDGES) == 156
    # Gaussian binomial recurrence, independent of the orbit enumeration.
    expected = [1]
    for n in range(1, 11):
        expected = [1] + [expected[d] + (1 << (n-d)) * expected[d-1]
                          for d in range(1, n)] + [1]
    counts = Counter()
    tested = Counter()
    exceptions = set()
    for image, multiplicity in projections():
        for kernel in spaces(4):
            for rows, weight in candidates(image, kernel):
                space = vectors(rows)
                internal = basis(x for x in space if x in WEDGES)
                extra = excess(space, internal)
                counts[len(rows)] += multiplicity * weight
                tested[extra] += 1
                if extra == 2 and internal:
                    exceptions.add(basis(rows))
    assert [counts[d] for d in range(11)] == expected
    print("spaces covered", sum(expected), expected)
    print("representative excess", sorted(tested.items()))
    special = basis([64, 388, 514, 257])
    block = orbit(special, list(transvections(5)))
    assert len(exceptions) == 26 and exceptions <= block
    print("exceptional representatives", len(exceptions), "orbit size", len(block))
    chronological(special)


if __name__ == "__main__":
    main()
