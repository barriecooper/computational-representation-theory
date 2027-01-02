"""Exact checks for the two purchases. Run without -O. No search over readers."""
from fractions import Fraction as F
from itertools import product

SIGNS = (-1, 1)
CODES = {0, 1, -1, F(1, 2), F(-1, 2), F(3, 8), F(-3, 8)}


def law(q):
    """Start at fair flips. Normalise the tilt separately in each visible cell."""
    states = {}
    for s, flag, y in product(SIGNS, (False, True), SIGNS):
        weight = 1 if flag or y == s else q
        z = 2 if flag else 1 + q
        states[s, flag, y] = F(1 if flag else 3, 8) * weight / z
    assert sum(states.values()) == 1
    assert sum(w for (_, flag, _), w in states.items() if flag) == F(1, 4)
    return states


def service(name, s, flag, y, tape, table):
    """Execute only the prefix needed for the purchase and terminal output."""
    log = [('sign', s)]
    stream = iter(tape)

    def coin():
        b = next(stream)
        log.append(('coin', b))
        return b

    if name in ('direct', 'emulate'):
        log.append(('flag', flag))
    if name == 'direct':
        buy = flag
    elif name == 'lazy':
        buy = coin() and coin()
    else:
        buy = s > 0 and coin()
    if buy:
        log.append(('exact', y))
    answer = y if buy else s * table
    assert answer in CODES
    return tuple(log), answer


def replay(q, name, table):
    error = calls = draws = F(0)
    for (s, flag, y), w in law(q).items():
        for tape in product((False, True), repeat=2):
            h, a = service(name, s, flag, y, tape, table)
            if name == 'emulate':
                old, b = service('asymmetric', s, flag, y, tape, table)
                assert (h[:1] + h[2:], a) == (old, b)
            error += w * (y-a)**2 / 4
            calls += w * (h[-1][0] == 'exact') / 4
            draws += w * sum(i == 'coin' for i, _ in h) / 4
    assert calls == F(1, 4)
    fee = F(1, 32) if name in ('direct', 'emulate') else 0
    score = 3 + error + fee + draws / 128
    print(q, name, error, calls, draws, score)
    return error, draws, score


def cells(q):
    now = later = F(0)
    states = law(q)
    for s, flag in product(SIGNS, (False, True)):
        w = sum(states[s, flag, y] for y in SIGNS)
        m = sum(states[s, flag, y] * y for y in SIGNS) / w
        b = 2 * sum(v*y for (t, _, y), v in states.items() if t == s)
        now += w * F(3, 4) * (m-b)**2
        later += w * (flag-F(1, 4)) * (1-m*m)
    return now, later


def rare(r):
    """Both laws give the rare flag mass r. A fresh coin splits it in half."""
    p = (1-r, r/4, 3*r/4)
    q = (1-r, 3*r/4, r/4)
    tv = sum(abs(a-b) for a, b in zip(p, q)) / 2

    def post(weights):
        a, b = weights[1]/2, weights[2]/2
        return (a-b)/(a+b)

    ratio = [b/a for a, b in zip(p, q)]
    assert post(q) == post([a*l for a, l in zip(p, ratio)])
    assert tv == r/2 and post(q)-post(p) == 1
    print('rare mass, total variation, conditional shift', r, tv, post(q)-post(p))


if __name__ == '__main__':
    q = F(1, 3)
    flag = replay(q, 'direct', F(1, 2))
    blind = replay(q, 'asymmetric', F(3, 8))
    copy = replay(q, 'emulate', F(3, 8))
    assert flag[:2] == (F(9, 16), 0) and blind[:2] == (F(165, 256), F(1, 2))
    assert flag[2] < blind[2] and copy[2]-blind[2] == F(1, 32)
    assert cells(q) == (F(9, 256), F(12, 256))
    assert cells(F(1)) == (0, 0)
    lazy = replay(F(1), 'lazy', 0)
    assert lazy[:2] == (F(3, 4), F(3, 2))
    for q in (F(99, 101), F(1), F(101, 99)):
        blind = replay(q, 'asymmetric', 0)
        flag = replay(q, 'direct', 0)
        assert blind[2] < lazy[2] < flag[2]
        for s, w in law(q).items():
            assert F(99, 100) <= w/law(F(1))[s] <= F(101, 100)
    for n in (4, 40, 120):
        rare(F(1, 2**n))
