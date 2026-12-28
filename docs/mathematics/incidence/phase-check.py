"""Exact forward and signed controls in Q[w]/(1+w+w²), with w nonreal."""
from fractions import Fraction as F
from itertools import product
from typing import NamedTuple


class E(NamedTuple):
    a: F
    b: F = F(0)

    def __add__(x, y):
        return E(x.a+y.a, x.b+y.b)

    def __neg__(x):
        return E(-x.a, -x.b)

    def __mul__(x, y):
        return E(x.a*y.a-x.b*y.b, x.a*y.b+x.b*y.a-x.b*y.b)

    def bar(x):
        return E(x.a-x.b, -x.b)

    def norm2(x):
        return x.a*x.a-x.a*x.b+x.b*x.b


zero, one, w = E(F(0)), E(F(1)), E(F(0), F(1))
phases = [one, w, w*w]


def read(j, t, c, k):
    z = E(t)*c
    return phases[j]*z + k*phases[2*j % 3]*z*z


def total(xs):
    return sum(xs, zero)


def audit(rows):
    # S=2, K=r=1. A single shared parameter in each hypothesis.
    n = len(rows)
    x = [E(t)*phases[j] for j, t in rows]
    counts = [sum(t for j, t in rows if j == i) for i in range(3)]
    corr = total(a.bar()*a*a for a in x)
    unit = all(a.norm2() == 1 for a in x)
    if unit:
        assert (corr == zero) == (len(set(counts)) == 1)
    if unit and corr == zero:
        c, k = E(F(1), F(-1)), w
        data = [read(j, t, c, k) for j, t in rows]
        weights = [a.bar()*E(F(1, n)) for a in x]
        assert sum(a.norm2() for a in weights)*n == 1
        assert total(a*(y+z) for a, y, z in zip(weights, data, x)) == c+one
        return True
    # Strict counter-witness for this finite grid. Cancel the raw vector.
    s = F(101, 100)
    d = -corr.bar()*E(F(1, n)) if unit else zero
    k = d*E(1/s)
    c = E(s)
    assert k.norm2() <= 1 and 1 < c.norm2() <= 4
    z = [-read(j, t, c, k) for j, t in rows]
    assert sum(a.norm2() for a in z) <= n
    for (j, t), noise in zip(rows, z):
        assert read(j, t, -c, -k) == noise
    return False


def main():
    assert w*w*w == one
    for j in range(3):
        assert read(j, 1, w, -w) == read((j+1) % 3, 1, one, -w)
    for name, options, n, expected in [
        ("forward", list(product(range(3), [1])), 3, 6),
        ("missing channel", list(product(range(2), [1])), 3, 0),
        ("signed", list(product(range(3), [-1, 1])), 3, 12),
        ("one signed channel", list(product([0], [-1, 1])), 3, 0),
        ("balanced pair", list(product([0], [-1, 1])), 2, 2),
        ("two forward orbits", list(product(range(3), [1])), 6, 90),
        ("short steps", list(product(range(3), [F(1, 2), 1])), 3, 6),
    ]:
        wins = sum(audit(rows) for rows in product(options, repeat=n))
        assert wins == expected
        print(name, wins, "of", len(options)**n)
    # The uniform three-reading bound from the guide.
    assert F(101, 100)**2 * (3-F(1, 12)) < 3
    # Two identical characters. Squared distance from e1 to span(a,b).
    def gain2(a, b):
        return F(b*b, a*a+b*b)
    assert [gain2(*p) for p in [(0, 1), (1, 0), (2, 1)]] == [1, 0, F(1, 5)]


if __name__ == "__main__":
    main()
