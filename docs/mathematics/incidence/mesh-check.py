"""Replay selected routes independently of the covering proofs. Run without -O."""
from collections import deque
from fractions import Fraction as F


def mesh(n, sectors=None):
    """Build undirected face neighbours from rows, including a circular seam."""
    edges = {}
    for j in range(n + 1):
        size = sectors or 2**j
        for i in range(size):
            x = j, i
            edges[x] = set()
            adjacent = []
            if i:
                adjacent.append((j, i - 1))
            if j:
                adjacent.append((j - 1, i if sectors else i // 2))
            if sectors and i == size - 1:
                adjacent.append((j, 0))
            for y in adjacent:
                edges[x].add(y)
                edges[y].add(x)
    return edges


def distances(edges, x):
    d = {x: 0}
    queue = deque([x])
    while queue:
        u = queue.popleft()
        for v in edges[u]:
            if v not in d:
                d[v] = d[u] + 1
                queue.append(v)
    return d


def strip():
    assert mesh(0) == {(0, 0): set()}
    edges = mesh(4)
    d = distances(edges, (4, 0))
    assert d[4, 15] == 7 < 15 and d[4, 15] < 8  # finer than the root route
    for (j, i), length in d.items():
        assert i * 2**(4-j) <= 2**length - 1
    # Check the squared physical displacement from the rightmost leaf to its
    # ancestor two rows up, with no rounding of coordinates.
    def centre(j, i):
        return F(2*i + 1, 2**(j+1)), F(3, 2**(j+2))
    a, b = centre(4, 15), centre(2, 3)
    assert sum((x-y)**2 for x, y in zip(a, b)) <= (F(1, 4)-F(1, 16))**2
    print("strip: 7 hops vs 15 along the row and 8 through the root")


def packet():
    edges = mesh(10, 4)
    assert distances(mesh(0, 4), (0, 0))[0, 3] == 1
    d = distances(edges, (10, 0))
    assert d[10, 3] == 1 and d[0, 0] == 10 and (11, 0) not in edges
    ports = [(j, i) for j in range(0, 11, 3) for i in range(4)]
    for x, expected in [((0, 0), 32), ((8, 3), 33), ((10, 3), 33)]:
        j, i = x
        k = 4*(j//3) + i
        word = format(k, '04b')[::-1]
        s = ports[int(word[::-1], 2)]
        assert ports.index(s) == k
        y, charge = s, 3 + 5*len(word) + 4 + 1 + 2
        if y[0] < j:
            z = y[0]+1, i
            assert z in edges[y]
            y, charge = z, charge+1
        # Distance to the query plus an offset attains the local error.
        field = distances(edges, x)
        output = 17 + field[y]
        assert abs(output-17) <= 1 and charge+2 == expected
        print(x, word, s, y, output, charge+2, "scan comparisons", k+1)
    wrong = ports[int(word[:3][::-1], 2)]
    assert distances(edges, wrong)[x] > 2
    print("truncated address fails at", x, "from", wrong)


if __name__ == "__main__":
    strip()
    packet()
