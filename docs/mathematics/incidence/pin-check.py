"""Exact checks for grounding, placement, dispatch and a two-vertex separator.

The oracle uses current balance on the full graph. It knows no gap formula.
Only the separately tested placement algorithm uses resistance distances.
Run with Python 3 and assertions enabled. No external packages.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, combinations, product


def solve(rows):
    """Gauss-Jordan elimination on an augmented matrix over Q."""
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [v - row[i] * w for v, w in zip(row, rows[i])]
    return [row[-1] for row in rows]


def current(edges, x, v):
    return sum((x[a] - x[b]) / r * ((v == a) - (v == b)) for a, b, r in edges)


def energy(edges, x):
    return sum((x[a] - x[b]) ** 2 / r for a, b, r in edges)


@cache
def grounded(edges, pins, v):
    """Inject unit current at v. Return drop and harmonic decoder weights."""
    assert pins and all(r > 0 for _, _, r in edges)
    if v in pins:
        return Q(0), tuple(Q(i == v) for i in pins)
    vertices = sorted({i for a, b, _ in edges for i in (a, b)})
    free = [i for i in vertices if i not in pins]
    columns = [{j: Q(i == j) for j in vertices} for i in free]
    z = dict.fromkeys(pins, Q(0))
    z.update(zip(free, solve([[current(edges, col, i) for col in columns] +
                              [Q(i == v)] for i in free])))
    assert all(current(edges, z, i) == (i == v) for i in free)
    weights = tuple(-current(edges, z, i) for i in pins)
    assert sum(weights) == 1 and min(weights) >= 0
    assert energy(edges, z) == z[v] > 0
    return z[v], weights


def best(edges, pins, k, v):
    return min((loss, m, s, weights)
               for m in range(1, k + 1) for s in combinations(pins, m)
               for loss, weights in [grounded(edges, s, v)])


def path(lengths):
    return tuple((i, i+1, Q(r)) for i, r in enumerate(lengths))


def positions(lengths):
    return list(accumulate(map(Q, lengths), initial=Q(0)))


def gaps(lengths, reads):
    p = positions(lengths)

    def loss(i, j, v):
        a, b = p[v] - p[i], p[j] - p[v]
        return min(a, b) if reads == 1 else a*b/(a+b)

    return {(i, j): max((loss(i, j, v) for v in range(i+1, j)), default=Q(0))
            for j in range(1, len(p)) for i in range(j)}


def design(n, scores, extra):
    """Bottleneck recurrence, with predecessor addresses for reconstruction."""
    cost = {0: Q(0)}
    back = {}
    for step in range(1, extra+2):
        nxt = {}
        for j in range(step, n+1):
            nxt[j], back[step, j] = min((max(cost[i], scores[i, j]), i)
                                        for i in cost if i < j)
        cost = nxt
    pins = [n]
    for step in range(extra+1, 0, -1):
        pins.append(back[step, pins[-1]])
    return cost[n], tuple(reversed(pins))


def deploy(lengths, pins, reads, order, cap=None):
    """Generate stored charts. Replay each first-hit trace on a sample field."""
    edges = path(lengths)
    table = []
    for rank, v in enumerate(order, 1):
        assert cap is None or cap >= rank + 1
        k = 1 if cap is not None and cap < rank + 5 else reads
        loss, m, addresses, weights = best(edges, pins, k, v)
        assert m in (1, 2)
        table.append((v, loss, addresses, weights))
    field = [Q(i*i-3, 7) for i in range(len(order))]
    worst = Q(0)
    charges = []
    for query in order:
        log = []
        for v, loss, addresses, weights in table:
            log.append(('test', v, v == query))
            if v == query:
                values = []
                for i in addresses:
                    assert i in pins
                    log.append(('read', i))
                    values.append(field[i])
                if len(values) == 1:
                    result = values[0]
                else:
                    result = weights[0]*values[0] + weights[1]*values[1]
                    log.extend(['multiply', 'multiply', 'add'])
                assert (result-field[v])**2 <= loss * energy(edges, field)
                worst = max(worst, loss)
                charges.append(len(log))
                break
        else:
            raise AssertionError('uncovered query')
    assert cap is None or max(charges) <= cap
    storage = sum(1 + len(s) + (2 if len(s) == 2 else 0) for _, _, s, _ in table)
    return worst, max(charges), storage


def check_paths():
    count = 0
    for n in range(1, 6):
        for lengths in product([1, 3], repeat=n):
            edges = path(lengths)
            for k in (1, 2):
                scores = gaps(lengths, k)
                for extra in range(n):
                    def objective(s):
                        return max(best(edges, s, k, v)[0] for v in range(n+1))
                    optimum = min(objective((0, *s, n))
                                  for s in combinations(range(1, n), extra))
                    value, pins = design(n, scores, extra)
                    assert len(set(pins)) == extra+2
                    assert optimum == value == objective(pins)
                    count += 1
    print(count, 'budget and mesh comparisons passed')


def five():
    for first, k, cap, expected in [
        (1, 2, None, '2/3 1/2 2/3'), (6, 2, None, '2/3 6/7 3/2'),
        (1, 1, None, '1 1 1'), (6, 1, None, '1 1 2'),
        (1, 2, 8, '1 1 2/3')]:
        rows = [deploy((first, 1, 1, 1), (0, i, 4), k, range(5), cap)
                for i in (1, 2, 3)]
        actual = ' '.join(str(t[0]) for t in rows)
        assert actual == expected, actual
        print(first, k, cap, actual, 'max work and row words', [t[1:] for t in rows])
    assert deploy((1,)*4, (0, 2, 4), 2, (1, 3, 0, 2, 4), 8)[0] == Q(1, 2)


def subdivision():
    original = path((6, 1, 1, 1))
    refined = path((1, 2, 3, 1, 1, 1))
    image = (0, 3, 4, 5, 6)
    for i, k, v in product((1, 2, 3), (1, 2), range(5)):
        pins = (0, i, 4)
        new = tuple(image[j] for j in pins)
        assert best(original, pins, k, v)[0] == best(refined, new, k, image[v])[0]
    assert best(refined, (0, 3, 6), 2, 2)[0] == Q(3, 2) > Q(2, 3)
    # Unit work assigned to every subedge changes the old 6 to 3.
    assert best(path((1,)*6), (0, 4, 6), 2, 3)[0] == Q(3, 4) != Q(6, 7)
    print('30 transported query prices, new midpoint and unit-work controls passed')


def bags():
    core = (('A', 'h', Q(1)), ('A', 'k', Q(1)),
            ('B', 'h', Q(1, 2)), ('B', 'k', Q(1)))

    def whole(s):
        return (('A', 'm', s), ('m', 'h', 1-s), core[1], core[2],
                ('B', 'n', Q(1, 2)), ('n', 'k', Q(1, 2)))

    x, y = whole(Q(1, 2)), whole(Q(1, 4))
    for pin, r, weights in [('h', Q(2, 5), (Q(1, 5), Q(4, 5))),
                            ('k', Q(3, 5), (Q(2, 5), Q(3, 5)))]:
        for graph in (core, x, y):
            optimum = best(graph, ('A', pin), 2, 'B')
            assert optimum == (r, 2, ('A', pin), weights)
        print(pin, r, 'decoder', *weights)
    assert grounded(x, ('A',), 'B')[0] == Q(6, 7)
    assert grounded(x, ('A', 'h'), 'm')[0] == Q(1, 4)
    assert grounded(y, ('A', 'h'), 'm')[0] == Q(3, 16)
    # Counterfactual: h costs three reads, beyond the two-unit cap.
    assert best(y, ('A',), 2, 'B')[0] > best(y, ('A', 'k'), 2, 'B')[0]
    print('glued drop, ambient and changed affordability controls passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    five()
    subdivision()
    bags()
    check_paths()
