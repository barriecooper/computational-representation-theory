"""Rational controls for separator prices. Run with Python 3, no packages."""
from fractions import Fraction
from itertools import combinations, product


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for j in range(len(v)):
            a = v[j]
            if a:
                if j not in basis:
                    basis[j] = [x / a for x in v]
                    break
                v = [x - a*y for x, y in zip(v, basis[j])]
    return len(basis)


def block(m, rows, cols):
    return [[m[i][j] for j in cols] for i in rows]


def star(m, hub, bags):
    """Read only specified blocks. Compare with supplied symmetric witness."""
    assert all(list(col) == row for col, row in zip(zip(*m), m))
    r = rank(block(m, hub, range(len(m))))
    needs = []
    for b in bags:
        local = rank(block(m, b, b))
        loss = r - rank(block(m, hub, b))
        needs.append((local, loss, local + 2*loss))
    d = max(x[2] for x in needs)
    assert rank(m) == d
    return needs, (d+1)//2


def full(rows):
    # Each row is one probe. The unspecified private block is set to zero.
    n, p = len(rows[0]), len(rows)
    m = [[0]*n + list(v) for v in zip(*rows)]
    m += [list(v) + [0]*p for v in rows]
    needs, price = star(m, range(n), [list(range(n))+[n+i] for i in range(p)])
    assert price == rank(rows)
    assert all(d in (0, 2) for d, _, _ in needs)
    return price


def cycles():
    # All signed partial graphs on four vertices. Compare exhaustive
    # rank-one sign assignments with independent cycle products.
    edges = list(combinations(range(4), 2))
    counts = [0, 0, 0]
    for pattern in product((-1, 0, 1), repeat=len(edges)):
        obs = [(i, j, s) for (i, j), s in zip(edges, pattern) if s]
        feasible = any(all(x[j] == s*x[i] for i, j, s in obs)
                       for x in product((-1, 1), repeat=4))
        balanced = True
        for bits in product((0, 1), repeat=len(obs)):
            degree = [0]*4
            sign = 1
            for bit, (i, j, s) in zip(bits, obs):
                if bit:
                    degree[i] += 1
                    degree[j] += 1
                    sign *= s
            if all(d % 2 == 0 for d in degree) and sign < 0:
                balanced = False
        assert balanced == feasible
        table = []
        for i, j, s in obs:
            row = [1 + Fraction((s-1)*(t-i), j-i) for t in range(4)]
            assert row[i] == 1 and row[j] == s
            table.append(row)
        assert rank(table) <= 2
        counts[0 if not obs else 1 if feasible else 2] += 1
    return counts


if __name__ == "__main__":
    assert full([[1, 1], [2, 2]]) == 1
    for n in range(1, 10):
        assert full([[int(i == j) for i in range(n)] for j in range(n)]) == n
    print("Repeated direction costs one. Identity probes checked through nine.")
    # x is invisible alongside y, but z detects x. The fourth vector copies y.
    m = [[0, 0, 1, 0], [0, 1, 0, 1], [1, 0, 0, 0], [0, 1, 0, 1]]
    first = star(block(m, range(3), range(3)), [0], [[0, 1], [0, 2]])
    second = star(m, [0], [[0, 1], [0, 2, 3]])
    assert first == ([(1, 1, 3), (2, 0, 2)], 2)
    assert second == ([(1, 1, 3), (3, 0, 3)], 2)
    print("Odd rank, then spare local budget", first, second)
    print("Signed graphs by price 0, 1, 2", cycles())
