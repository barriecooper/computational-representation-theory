"""Independent rational controls for paid randomness. Run with assertions enabled."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


def pareto(points):
    # Protect every attainable integer allocation before mixing. No convex hull.
    kept = []
    for bill, gain in sorted(points.items()):
        if not kept or gain > kept[-1][1]:
            kept.append((bill, gain))
    return kept


def merge(left, right, charge=0, limit=None):
    out = {}
    for c, g in left:
        for b, h in right:
            k = c + b + charge
            if limit is None or k <= limit:
                out[k] = max(out.get(k, 0), g + h)
    return pareto(out)


def decision(q):
    # Weights are in units of one counting atom per target vector.
    pos, neg = q.denominator, q.numerator
    mass = 64 * (pos + neg)

    @cache
    def fixed(n, error):
        # n unread independent signs. Once the error has been queried,
        # the whole subtree has its branch weight as a common multiplier.
        scale = pos + neg if error else 1
        if n == 0:
            return [(0, scale)]  # exact full-sign code
        total = (2**n) * scale
        points = {0: 0}  # zero is optimal before completion
        arms = fixed(n-1, error)
        for c, g in merge(arms, arms, total):
            points[c] = max(points.get(c, 0), g)
        if error:
            sub = fixed(n, False)
            for c, g in merge([(pos*b, pos*h) for b, h in sub],
                              [(neg*b, neg*h) for b, h in sub], total):
                points[c] = max(points.get(c, 0), g)
        return pareto(points)

    v = fixed(6, True)
    noisy = 1 - min(((2-k)**2*pos + (2+k)**2*neg) * F(1, 4*(pos+neg))
                    for k in range(-2, 3))
    gains = []
    for d in range(4):
        gains.append(F(max(g for c, g in v if c <= mass*2**d), mass*2**d))
        if d < 3:
            v = merge(v, v, limit=8*mass)
    assert gains[0] == 0 and gains[1] < F(1, 8) and gains[2] == F(1, 8)
    assert F(17, 128) <= gains[3] < F(1, 6)
    if q == F(5, 11):
        assert noisy == gains[2] and gains[3] > noisy
    else:
        assert noisy == F(1, 6) > max(gains)
    print("odds", q, "noisy", noisy, "fine", *gains)


def gate_trace():
    # One full-scan tape and one early-exit tape in eight.
    cost = loss = 0
    for x in product((-1, 1), repeat=6):
        for tape in range(8):
            log, answer = [], 0
            if tape in (0, 1):
                for i in range(6):
                    log.append(x[i])
                    if tape == 1 and i < 4 and x[i] < 0:
                        break
                else:
                    answer = prod(log)
            cost += len(log)
            loss += (prod(x)-answer)**2
    assert F(cost, 512) == 1
    assert 1 - F(loss, 512) == F(17, 128) > F(1, 8)
    # Omitting the paid gate failures would understate the actual bill.
    assert F(6, 8) + F(6, 128) < 1
    # Dropping independence: a "fair" bit equal to parity needs no reads.
    assert sum(prod(x) for x in product((-1, 1), repeat=6)) == 0


def stopping():
    for d in (0, 3, 8, 12):
        draws = live = win = 0
        for tape in product((0, 1), repeat=d):
            r = 1
            for b in tape:
                draws += 1
                threshold, r = divmod(2*r, 6)
                if b != threshold:
                    win += b < threshold
                    break
            else:
                live += 1
        m = 2**d
        assert live == 1 and win == m//6
        assert F(draws, m) == 2 - F(2, m)
        assert 0 < F(1, 6) - F(win, m) < F(live, m)
        print("cap", d, "success", F(win, m), "draws", F(draws, m))


if __name__ == "__main__":
    for odds in (F(5, 11), F(7, 17)):
        decision(odds)
    gate_trace()
    stopping()
