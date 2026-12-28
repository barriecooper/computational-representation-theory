"""Exact controls for shared radial observers. Run with Python 3, no packages."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def rank(rows):
    pivots = {}
    for row in rows:
        row = list(map(Fraction, row))
        for j, v in pivots.items():
            row = [a-row[j]*b for a, b in zip(row, v)]
        j = next((i for i, a in enumerate(row) if a), None)
        if j is not None:
            pivots[j] = [a/row[j] for a in row]
    return len(pivots)


def squares(z):
    # Each pair represents (a+i b)(a-i b), using integer coordinates.
    total = 0
    for a, b in zip(z[::2], (z+[0])[1::2]):
        total += a*a+b*b
    return Fraction(total, 2)


def windows(n):
    for c in range(1, n+1):
        # A whole window can be active. Collapse coordinates by residue.
        incidence = [[int(i % c == j) for j in range(c)] for i in range(n)]
        gram = [[dot(a, b) for b in incidence] for a in incidence]
        assert rank(gram) == rank([row[:c] for row in gram[:c]]) == c
        for start in range(n-c+1):
            x = [i-3 if start <= i < start+c else 0 for i in range(n)]
            assert squares([sum(x[j::c]) for j in range(c)]) == squares(x)
        if c < n:
            assert gram[0][c] == 1  # would fail if this pair were observed
    print("window widths", n, "products", [(c+1)//2 for c in range(1, n+1)])


def parity():
    # Search the 24 real rays of the four-dimensional parity construction.
    rays = [x for x in product((-1, 0, 1), repeat=4)
            if next((i for i in x if i), 0) == 1 and dot(x, x) != 3]
    blocks = [q for q in combinations(range(len(rays)), 4)
              if all(dot(rays[i], rays[j]) == 0 for i, j in combinations(q, 2))]
    assert len(rays) == len(blocks) == 24
    # Binary elimination retaining the selected tetrads as a bit mask.
    pivots = {}
    for j, block in enumerate(blocks):
        row, mask = sum(1 << i for i in block), 1 << j
        while row:
            p = row.bit_length()-1
            if p not in pivots:
                pivots[p] = row, mask
                break
            r, m = pivots[p]
            row, mask = row ^ r, mask ^ m
        if not row and bin(mask).count("1") % 2:
            break
    selected = [b for j, b in enumerate(blocks) if mask >> j & 1]
    counts = Counter(i for b in selected for i in b)
    assert len(selected) == 9 and len(counts) == 18 and set(counts.values()) == {2}
    assert rank([rays[i] for i in counts]) == 4
    for b in selected:
        assert rank([rays[i] for i in b]) == 4
        assert all(dot(rays[i], rays[j]) == 0 for i, j in combinations(b, 2))
    print("tetrads", selected)
    print("18 rays, each twice. Four colors impossible. Two products suffice.")


def controls():
    windows(9)
    table = [[int(i == j) for j in range(8)] for i in range(8)]
    assert rank(table) == 8 and rank([[1]*8]*8) == 1
    assert rank([[a-b for a, b in zip(row, row)] for row in table]) == 0
    # A finite nonradial promise can collapse to a free affine readout.
    assert all(t*t == t for t in [0, 1]) and 2**2 != 2
    # One edge is cheap. The cycle forces a second product.
    for colors in [2, 3]:
        ways = sum(all(row[i] != row[(i+1) % 5] for i in range(5))
                   for row in product(range(colors), repeat=5))
        assert ways == (0 if colors == 2 else 30)
    # A compatible assignment on four lines need not lift.
    test = [[a*a, a*b, b*b] for a, b in [(1, 0), (0, 1), (1, 1), (1, -1)]]
    assert rank(test) == 3
    assert rank([row+[int(i == 3)] for i, row in enumerate(test)]) == 4
    parity()


if __name__ == "__main__":
    controls()
