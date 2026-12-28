"""Exact controls for changing observers. Run with python3 observer-check.py."""
from fractions import Fraction as F
from itertools import product
from math import comb


def square(series):
    """Replay one shared product, keeping the full univariate polynomial."""
    out = [0] * (2 * len(series) - 1)
    for i, a in enumerate(series):
        for j, b in enumerate(series):
            out[i + j] += a * b
    return out


def mixed(v, w):
    return F(v[0]*w[1] + v[1]*w[0], 2)


def check_kernel():
    # L(x,y)=(x,0). All possible normal corrections are multiples of x*x'.
    for a, b, c in product(range(-2, 3), repeat=3):
        def delta(v, w):
            return a*v[0]*w[0] + b*mixed(v, w) + c*v[1]*w[1]
        basis = [(1, 0), (0, 1)]
        residual = [delta(basis[1], w) for w in basis]
        fits = all(delta(v, w) == a*v[0]*w[0] for v, w in product(basis, repeat=2))
        assert fits == (residual == [0, 0])
    assert mixed((0, 1), (0, 1)) == 0 and mixed((0, 1), (1, 0)) == F(1, 2)


def check_power(m, surcharge):
    n = 2**m
    # Independent replay with origin at 0 and at 1.
    raw, shifted = [0, 1], [1, 1]
    for _ in range(m):
        raw, shifted = square(raw), square(shifted)
    assert raw == [0]*n + [1] and shifted[:3] == [1, n, comb(n, 2)]
    aligned = [0, 0] + [F(a, shifted[2]) for a in shifted[2:]]
    assert aligned[:3] == [0, 0, 1] and aligned[-1] != 0
    assert 2**(m-1) < len(raw)-1 <= 2**m
    for x, y in product([F(-2), F(1, 3), F(5, 4)], repeat=2):
        wire = x
        for _ in range(m):
            wire *= wire
        assert y + wire - x**n == y and y - wire + x**n == y
        h = x-1
        assert wire-1-n*h == sum(a*h**i for i, a in enumerate(shifted) if i >= 2)
        assert shifted[2]*sum(a*h**i for i, a in enumerate(aligned)) + 1 + n*h == wire
    # Squared unit-noise prices. Verify a matching tangent collision
    # without radicals by choosing the noise radius sqrt(1+n^2).
    row = (F(n, 1+n*n), F(n*n, 1+n*n))
    assert row[0] + n*row[1] == n
    assert sum(a*a for a in row)*(1+n*n) == n*n
    for h in (-1, 1):
        noise = (-h, -n*h)
        assert (h+noise[0], n*h+noise[1]) == (0, 0)
        assert sum(a*a for a in noise) == 1+n*n
    # Fresh balls on the nonlinear graph near 1. Two states share
    # their midpoint reading. A transported ball keeps the old collision.
    t = F(1, 1000*n)
    half = ((1+t)**n - (1-t)**n)/2
    mid = ((1+t)**n + (1-t)**n)/2
    for sign in (-1, 1):
        y = (1+sign*t)**n
        assert (mid-y)**2 == half**2
        assert (1+sign*t-1)**2 + (mid-y)**2 == t*t + half*half
    assert half >= n*t and t*t + half*half <= 2*n*n*t*t
    assert [(1+s*t-s*t, (1+s*t-s*t)**n) for s in (-1, 1)] == [(1, 1)]*2
    print(m, n, shifted[2], min(m, surcharge), sum(a*a for a in row))


if __name__ == "__main__":
    check_kernel()
    print("products exponent quadratic cheapest-extra-charge joint-risk-squared")
    for steps in (1, 2, 3, 6):
        check_power(steps, surcharge=2)
