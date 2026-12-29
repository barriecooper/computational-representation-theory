"""Exact optimization of the two-sensor menu. Run with assertions enabled."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


def optimizer(states, allowed, goal):
    # Weight units are 1/(4 * 2**n). Use doubled estimates for integral loss.
    weights = [w for _, w in states]
    target = [goal(x) for x, _ in states]
    columns = [sum(1 << i for i, (x, _) in enumerate(states) if query(x) == 1)
               for query in allowed]

    @cache
    def leaf(cell):
        positive = negative = 0
        while cell:
            low = cell & -cell
            i = low.bit_length() - 1
            if target[i] == 1:
                positive += weights[i]
            else:
                negative += weights[i]
            cell ^= low
        return min(positive * (2-q)**2 + negative * (-2-q)**2 for q in range(-2, 3))

    @cache
    def solve(cell, k):
        value = leaf(cell)
        if k:
            for col in columns:
                value = min(value, solve(cell & col, k-1) + solve(cell & ~col, k-1))
        return value

    return lambda k: Fraction(solve((1 << len(states))-1, k), 4 * sum(weights))


def free_loss(states, queries):
    # Arbitrary postprocessing uses the exact posterior in each cell.
    groups = {}
    for x, w in states:
        key = tuple(q(x) for q in queries)
        groups.setdefault(key, []).append((prod(x[:-1]), w))
    loss = 0
    for cell in groups.values():
        mean = Fraction(sum(y*w for y, w in cell), sum(w for _, w in cell))
        loss += sum(w*(y-mean)**2 for y, w in cell)
    return loss / sum(w for _, w in states)


def winners(table):
    least = min(table.values())
    return least, {name for name, risk in table.items() if risk == least}


def check(n):
    states = [(x, 3 if x[-1] == 1 else 1) for x in product((-1, 1), repeat=n+1)]
    raw = [lambda x, i=i: x[i] for i in range(n+1)]
    packages = {"noisy": [prod], "raw": raw, "both": raw + [prod]}
    fees = {"noisy": 3, "raw": 3, "both": 6}
    tests = {p: optimizer(states, qs, lambda x: prod(x[:-1])) for p, qs in packages.items()}
    free = {p: free_loss(states, qs) for p, qs in packages.items()}
    derived = optimizer(states, raw, prod)
    assert derived(n) > 0 and derived(n+1) == 0
    assert free == {"raw": 0, "both": 0, "noisy": Fraction(3, 4)}
    changes = []
    for b in range(max(10, n+6)):
        paid = {"abstain": 1}
        gratis = {"abstain": 1}
        for p, fee in fees.items():
            if b >= fee:
                gratis[p] = free[p]
            if b > fee:
                k = b-fee-1
                paid[p] = tests[p](k)
                forecast = {"raw": int(k < n), "noisy": 1 if not k else Fraction(3, 4),
                            "both": 1 if not k else (0 if n == 1 or k >= 2 else Fraction(3, 4))}
                assert paid[p] == forecast[p], (n, b, p, paid)
                # The upgraded raw package would include the supplied noisy address.
                assert tests["both"](k) <= tests["noisy"](k)
        risk, best = winners(paid)
        assert winners(gratis)[0] == int(b < 3)
        assert risk == (0 if b >= min(9, n+4) else 1 if b < 5 else Fraction(3, 4))
        if b == 5 and n >= 2:
            assert winners(gratis)[1] == {"raw"} and best == {"noisy"}
        key = str(risk), sorted(best)
        if not changes or key != changes[-1][1]:
            changes.append((b, key))
    print(n, "signs, first budgets for each paid outcome", changes)


if __name__ == "__main__":
    for width in (1, 2, 5, 6):
        check(width)
