"""Exact six-sign stopping frontiers. Run with assertions enabled."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


def frontier(rows):
    """Return deterministic nondominated pairs and their lower convex hull.

    Each row contains the purchased bits, hidden target and integer weight.
    Internal costs count weighted reads. Losses use doubled output labels.
    """
    @cache
    def solve(cell):
        mass = sum(rows[i][2] for i in cell)
        best = {0: min(sum(rows[i][2] * (2*rows[i][1] - code)**2 for i in cell)
                       for code in range(-2, 3))}
        for j in range(len(rows[0][0])):
            left = tuple(i for i in cell if rows[i][0][j] == -1)
            if not left or len(left) == len(cell):
                continue  # A known answer only adds cost, including any repeat.
            right = tuple(i for i in cell if rows[i][0][j] == 1)
            for c, u in solve(left):
                for d, v in solve(right):
                    bill = mass + c + d
                    best[bill] = min(best.get(bill, u+v), u+v)
        kept = []
        for cost, loss in sorted(best.items()):
            if not kept or loss < kept[-1][1]:
                kept.append((cost, loss))
        return kept

    total = sum(w for _, _, w in rows)
    points = [(F(c, total), F(u, 4*total)) for c, u in solve(tuple(range(len(rows))))]
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            a, b = hull[-2]
            c, d = hull[-1]
            if (d-b)*(x-c) < (y-d)*(c-a):
                break
            hull.pop()
        hull.append((x, y))
    return points, hull


def mixed(hull, allowance):
    for (x, y), (z, w) in zip(hull, hull[1:]):
        if allowance <= z:
            return y + (allowance-x)*(w-y)/(z-x)
    return hull[-1][1]


def replay(q, expected, winner):
    states = []
    for x in product((-1, 1), repeat=7):
        y = prod(x[:-1])
        supplied = y*x[-1]
        energy = (y-supplied)**2 // 4
        states.append((x, supplied, y, q.denominator * q**energy))
    assert all(w.denominator == 1 for _, _, _, w in states)
    packages = {
        "fine": [(x, y, int(w)) for x, _, y, w in states],
        "noisy": [((c,), y, int(w)) for _, c, y, w in states],
    }
    # Total five excludes joint acquisition. Buy once and reserve emission.
    r = F(5-3-1)
    fixed = {"abstain": F(1)}
    seeded = fixed.copy()
    for name, data in packages.items():
        points, hull = frontier(data)
        fixed[name] = min(v for c, v in points if c <= r)
        seeded[name] = mixed(hull, r)
        if name == "fine":
            assert hull == [(0, 1), (6, 0)]
            assert fixed[name] == 1 and seeded[name] == F(5, 6)
        else:
            assert fixed[name] == seeded[name] == 1-expected
            assert mixed(hull, F(1, 2)) == 1-expected/2
        print(q, name, len(points), "deterministic points, hull",
              [(str(x), str(y)) for x, y in hull])

    def winners(costs):
        return {p for p, v in costs.items() if v == min(costs.values())}

    assert winners(seeded) == winner
    assert winners(fixed) == ({"noisy"} if expected else set(fixed))
    print("  optimal fixed", sorted(winners(fixed)), "lottery", sorted(winners(seeded)))


if __name__ == "__main__":
    replay(F(1, 3), F(1, 4), {"noisy"})
    replay(F(7, 17), F(1, 6), {"noisy", "fine"})
    replay(F(5, 11), F(1, 8), {"fine"})
    replay(F(1), F(0), {"fine"})
