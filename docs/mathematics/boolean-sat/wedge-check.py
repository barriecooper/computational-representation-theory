"""Exhaustive binary wedge covers for <=4 inputs and two selected pencils.

Bit positions are lexicographic pairs of zero-based coordinates. A space
is its entire set of vectors. No orbit or symmetry pruning is used.
"""
from collections import Counter
from itertools import combinations


def wedge(n, a, b):
    return sum((((a >> i & b >> j) ^ (a >> j & b >> i)) & 1) << k
               for k, (i, j) in enumerate(combinations(range(n), 2)))


def extend(space, v):
    return space.union(x ^ v for x in space)


def span(vectors):
    space = frozenset({0})
    for v in vectors:
        if v not in space:
            space = extend(space, v)
    return space


def all_wedges(n):
    return {wedge(n, a, b) for a in range(1 << n) for b in range(1 << n)}


def generated(space, wedges):
    return span(space & wedges) == space


def one_extra(space, wedges):
    return any(generated(extend(space, v), wedges) for v in wedges - space)


def check_all(n):
    wedges = all_wedges(n)
    ambient = range(1 << (n * (n - 1) // 2))
    layer = {span([])}
    counts = Counter()
    while layer:
        following = set()
        for space in layer:
            d = len(space).bit_length() - 1
            extra = int(not generated(space, wedges))
            if extra and not one_extra(space, wedges):
                raise AssertionError((n, space))
            counts[d, d + extra] += 1
            following.update(extend(space, x) for x in ambient if x not in space)
        layer = following
    print(n, sum(counts.values()), sorted(counts.items()))


def pencil(n, pairs, cost):
    def edge(i, j):
        return wedge(n, 1 << (i - 1), 1 << (j - 1))

    def form(indices):
        result = 0
        for i, j in zip(indices[::2], indices[1::2], strict=True):
            result ^= edge(i, j)
        return result

    space = span(map(form, pairs))
    wedges = all_wedges(n)
    if len(space) != 4 or space & wedges != {0} or one_extra(space, wedges) != (cost == 3):
        raise AssertionError((n, space))
    print(n, pairs, "nonzero wedges", len(wedges) - 1, "minimum", cost)


if __name__ == "__main__":
    for size in range(5):
        check_all(size)
    pencil(4, [(1, 2, 3, 4), (1, 2, 1, 3, 2, 4)], 3)
    pencil(6, [(1, 3, 2, 4), (1, 5, 2, 6)], 4)
