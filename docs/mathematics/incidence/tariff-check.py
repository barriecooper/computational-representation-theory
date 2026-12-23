"""Exact point readings, independent of the small seed test. Run with assertions."""
from fractions import Fraction as F
from itertools import combinations, permutations


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for j, b in basis.items():
            v = [a-v[j]*c for a, c in zip(v, b)]
        if any(v):
            i = next(k for k, x in enumerate(v) if x)
            basis[i] = [x/v[i] for x in v]
    return len(basis)


def orbit(x, y):
    return set(permutations((x, y, -x-y)))


def reading(x, y, z):
    q = x*x+y*y+z*z
    return [x-z, y-z, x*x-z*z, y*y-z*z, q*(x-z), q*(y-z)]


def subsets(pool):
    return [frozenset(t) for k in range(len(pool)+1) for t in combinations(pool, k)]


points = dict(A=orbit(1, 1), B=orbit(2, 2), C=orbit(F(-2, 7), F(-11, 7)),
              D=orbit(3, 3), E=orbit(-2, 1), Z=orbit(0, 0))
keys = dict(A={6, 7}, B={8, 9, 10, 11}, C=set(range(5)), D=set(range(6)))
price = {i: len(v) for i, v in keys.items()}
cost = lambda s: sum(price[i] for i in s)
shared = lambda s: len(set().union(*(keys[i] for i in s)))
assert points['A'] == points['E'] and len(points['C']) == 6
assert {sum(x*x for x in p) for p in points['A'] | points['C']} == {6}
assert {sum(x*x for x in p) for p in points['B']} == {24}
r = {s: rank(reading(*p) for i in s for p in points[i]) for s in subsets(points)}
assert [r[frozenset(s)] for s in ('A', 'B', 'C', 'AB', 'AC', 'BC', 'ABC')] == [2,2,4,4,4,6,6]
assert all(r[s] == r[(s-{'Z','E'}) | ({'A'} if 'E' in s else set())] for s in r)
assert all(r[s|t]+r[s&t] <= r[s]+r[t] for s in r for t in r)
assert all((r[s] == 6) == any(r[t] == 6 for t in subsets(s) if len(t) <= 3) for s in r)


def paths(p, path=''):
    s = frozenset(path)
    if r[s] == 6:
        return {path: sum(p[i] for i in s)}
    gain = {i: F(r[s|{i}]-r[s], p[i]) for i in p.keys()-s}
    return {k: v for i in gain if gain[i] == max(gain.values())
            for k, v in paths(p, path+i).items()}


assert paths(dict(A=2, B=4, C=5)) == {'ABC': 11}
control = paths(dict(A=3, B=3, C=6))
assert control == {'ABC': 12, 'BAC': 12, 'BC': 9, 'CB': 9}
print('distinct-point greedy paths', control)
for tariff, expected in [(cost, (9, ['BC'])), (shared, (6, ['CD']))]:
    feasible = [s for s in subsets(keys) if r[s] == 6]
    best = min(map(tariff, feasible))
    winners = sorted(''.join(sorted(s)) for s in feasible if tariff(s) == best)
    assert (best, winners) == expected
    print(best, winners)
