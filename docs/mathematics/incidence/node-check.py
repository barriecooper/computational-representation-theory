"""Independent Lagrange and product controls. Python 3.10+, SymPy 1.14, mpmath 1.3."""
from mpmath import mp
from sympy import I, Rational as Q, S, conjugate, expand, prod, simplify, sqrt, symbols

X = symbols("X")
mp.dps = 85


def phase(x):
    return conjugate(x)/abs(x) if x != 0 else S.Zero


def numeric(x):
    a, b = x.as_real_imag()
    return mp.mpc(str(a.evalf(85)), str(b.evalf(85)))


def factors(p, n):
    """Split independently computed roots. Keep explicit zero roots out of the solver."""
    cs = [numeric(p.coeff(X, k)) for k in range(2*n-1)]
    while not cs[-1]:
        cs.pop()
    roots = []
    while not cs[0]:
        roots.append(mp.mpc(0))
        cs.pop(0)
    if len(cs) > 1:
        roots += mp.polyroots(cs[::-1], maxsteps=500, extraprec=150)
    assert len(roots) <= 2*n-2
    f = lambda z: cs[-1]*mp.fprod(z-x for x in roots[:n-1])
    g = lambda z: mp.fprod(z-x for x in roots[n-1:])
    return f, g


def inspect(label, nodes, delta, ball=False):
    z = list(map(S, nodes))
    n = len(z)
    if len(set(z)) < n:
        # Arbitrary multiples still vanish. Test the linear coefficient directly.
        assert n == 2 and all(10**8*(x-z[0]) == 0 for x in z)
        print(label, "singular")
        return
    basis = [expand(prod((X-y)/(x-y) for y in z if y != x)) for x in z]

    def interpolate(values):
        return expand(sum(a*b for a, b in zip(values, basis, strict=True)))

    for k in range(n):
        assert simplify(interpolate([x**k for x in z])-X**k) == 0
    tails = [interpolate([x**j for x in z]) for j in range(n, 2*n-1)]
    prices = []
    rows = []
    for k in range(n):
        a = [l.coeff(X, k) for l in basis]
        b = [l.coeff(X, k) for l in tails]
        rows.append(b)
        h = [phase(v) for v in b]
        if ball:
            length = sqrt(sum(abs(v)**2 for v in a))
            errors = [delta*conjugate(v)/length for v in a]
            assert simplify(sum(abs(e)**2 for e in errors)-delta**2) == 0
        else:
            length = sum(abs(v) for v in a)
            errors = [delta*phase(v) for v in a]
            assert all(simplify(abs(e)-delta) <= 0 for e in errors)
        cost = simplify(sum(abs(v) for v in b)+delta*length)
        prices.append(cost)
        tail = sum(v*X**(n+j) for j, v in enumerate(h))
        low = -interpolate([tail.subs(X, x)+e for x, e in zip(z, errors)])
        p = expand(low+tail)
        assert simplify(p.coeff(X, k)+cost) == 0
        assert all(abs(v) <= 1 for v in h)
        f, g = factors(p, n)
        for sign in [1, -1]:
            history = []
            for j, e in enumerate(errors):
                # Nonconstant policy. Any nonzero prefix selects the origin.
                x = z[j] if not any(history) else S.Zero
                history.append(simplify(sign*(p.subs(X, x)+e)))
                w = numeric(x)
                assert abs(sign*f(w)*g(w)+sign*numeric(e)) < mp.mpf('1e-65')
            assert history == [0]*n
        # Independent nonzero product, with every coordinate read out.
        q = expand((1+X**(n-1))*(2+X**(n-1)))
        observed = interpolate([q.subs(X, x)+e for x, e in zip(z, errors)])
        predicted = sum(v*q.coeff(X, n+j) for j, v in enumerate(b))
        predicted += sum(v*e for v, e in zip(a, errors))
        assert simplify(observed.coeff(X, k)-q.coeff(X, k)-predicted) == 0
    print(label, "ball" if ball else "box", prices)
    return prices, rows


def main():
    d = Q(1, 100)
    inspect("repeat", [1, 1], d)
    near, _ = inspect("near", [1, 1-Q(1, 10000)], d)
    assert near[1] > 200
    pair, _ = inspect("corrected", [1, I], Q(1, 4))
    assert pair[1] == 5*sqrt(2)/4
    uneven, _ = inspect("unequal", [Q(3, 5), -Q(2, 5)], d)
    assert uneven == [Q(1, 4), Q(11, 50)]
    circle, _ = inspect("floor", [Q(1, 2), -Q(1, 2)], d)
    assert circle[0] == Q(13, 50)
    nodes = [1, I, (3+4*I)/5]
    box, rows = inspect("triangle", nodes, d)
    ball, _ = inspect("triangle", nodes, d, True)
    t = abs(sum(nodes))
    assert all(rows[1]) and simplify(sum(map(abs, rows[1]))-t-abs(1-t*t)) == 0
    assert all(a > b for a, b in zip(box, ball))
    inspect("mixed radii", [0, Q(1, 2), -I], d)
    square = [1, I, -1, -I]
    assert inspect("square", square, d)[0] == inspect("square", square, 2*d, True)[0]


if __name__ == "__main__":
    main()
