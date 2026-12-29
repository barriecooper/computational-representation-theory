"""Run python3 variational-check.py with SymPy and NumPy.

All checks through upgrade() are exact. The seeded complex128 trials test
the spectral argument numerically at tolerance 1e-8. Run without -O.
"""
from itertools import combinations, permutations
from math import prod

import numpy as np
from sympy import I, Matrix, Rational, diag, eye, zeros


def polar(a, b, d):
    return a.row_join(b).col_join(b.T.row_join(d))


def coupling(roots, k):
    # Singular values are squares, so all four objectives are integral.
    n = len(roots)
    d = 2*(n-k)
    assert 0 < d <= n
    tail = roots[-d:]
    weights = [u*v for u, v in zip(tail, reversed(tail))]
    # Compare the product prices at p = 1, 2, 4 and infinity. Square the
    # p = 4 price so the comparisons stay in integer arithmetic.
    def costs(w):
        return sum(w)**2, sum(x*x for x in w), sum(x**4 for x in w), max(w)**2

    optimum = costs(weights)
    count = 0
    # Both supports vary independently. Ties retain their original indices.
    for left in combinations(range(n), d):
        for right in permutations(range(n), d):
            trial = costs([roots[i]*roots[j] for i, j in zip(left, right)])
            assert all(a <= b for a, b in zip(optimum, trial))
            count += 1

    # Check the attaining stripe in a larger, singular rectangular problem.
    b, a, u = zeros(n+1, n+2), zeros(n+1), zeros(n+2)
    for i, x in enumerate(roots):
        b[i, i] = x*x
    for i, w in enumerate(weights):
        a[n-d+i, n-1-i] = u[n-d+i, n-1-i] = w
    assert a == a.T and u == u.T and b.rank() == n
    assert polar(a, b, u).rank() == 2*k
    # A whole dormant coordinate lies in the kernel after padding.
    silent = zeros(a.rows+u.rows, 1)
    silent[-1] = 1
    assert polar(a, b, u)*silent == 0*silent
    # Averaging opposite sign optimizers breaches this rank budget.
    # The resulting zero-pure bank is feasible at k = n.
    assert polar(-a, b, -u).rank() == 2*k
    assert ((polar(a, b, u)+polar(-a, b, -u))/2).rank() == 2*n
    for block in (a, u):
        assert block.H*block == diag(*([0]*(n-d) + [w*w for w in weights]
                                       + [0]*(block.rows-n)))
    print(n, k, count, 'indexed partial matchings, p1 p2 p4² p∞', optimum)


def ties():
    # For four equal singular values every permutation is optimal.
    # The kernel equations force A and D directly on the full frames.
    total = 0
    for pi in permutations(range(4)):
        y = eye(4)[:, list(pi)]
        a, d = -y, -y.T
        assert polar(a, eye(4), d)*eye(4).col_join(y) == zeros(8, 4)
        assert polar(a, eye(4), d).rank() == 4
        symmetric = a == a.T and d == d.T
        assert symmetric == all(pi[pi[i]] == i for i in range(4))
        total += int(symmetric)
    assert total == 10
    # A tied fractional plan with a symmetric zero diagonal on a triple.
    # Any active column contributing to a diagonal zero has disjoint
    # X and Y supports there. This plan is a transport control only.
    cycle = eye(4)[:, [1, 2, 0, 3]]
    plan = (cycle + cycle.T)/2
    assert plan*Matrix.ones(4, 1) == Matrix.ones(4, 1)
    assert plan.T == plan and sum(plan) == 4
    print('10 of 24 tied permutation graphs lift, fractional cost 4')


def conservation():
    a, b, d = diag(0, 2, 1), diag(3, 2*I, 1), diag(0, -2, 1)
    s = eye(3)
    s[0, 2] = 1+I
    t = b.inv()*s.inv().T*b
    assert s.T*b*t == b
    r = b.inv().T*d*b.inv()*a
    aa, dd = s.T*a*s, t.T*d*t
    moved = b.inv().T*dd*b.inv()*aa
    assert moved == s.inv()*r*s and moved != r
    assert (aa.H*aa).trace()*(dd.H*dd).trace() != (a.H*a).trace()*(d.H*d).trace()
    for x, y, f in [(a, d, r), (aa, dd, moved)]:
        m = polar(x, b, y)
        basis = (f-eye(3)).nullspace()
        assert m.rank() == 4 == 6-len(basis)
        for v in basis:
            assert m*v.col_join(-b.inv()*x*v) == zeros(6, 1)
    assert a.row_join(b).col_join(b.H.row_join(d)).rank() == 5
    print('similarity and kernel passed, adjoint substitution changes rank 4 to 5')


def monitor():
    j, unit = Matrix([[0, 1], [-1, 0]]), eye(2)
    minus, plus = (-j).row_join(unit), j.row_join(unit)
    h = 5*minus.H*minus + plus.H*plus
    assert h.eigenvals() == {2: 2, 10: 2}
    for b, a in [(unit, unit), (unit, Matrix([[1, I], [I, 2]])), (j, unit)]:
        m = polar(a, b, b.T*a.inv()*b)
        z = Matrix.hstack(*m.nullspace())
        assert z.cols == 2
        # Compression in an arbitrary kernel basis requires the Gram inverse.
        energy = (z.H*z).inv()*z.H*h*z
        assert energy.trace().expand() == (12 if b == unit else 4)
        if a == unit:
            assert energy == (6 if b == unit else 2)*unit
    for c, s, passes in [(4, 3, False), (3, 4, True)]:
        b = (c*unit+s*j)/5
        assert b.T*b == unit
        m = polar(unit, b, unit)
        z = Matrix.hstack(*m.nullspace())
        price = 6 - 4*Rational(s, 5)
        assert (z.H*z).inv()*z.H*h*z == price*unit
        assert bool(price <= 3) == passes
    print('monitor cap 3 rejects 6 and 18/5, admits 14/5 and 2')


def upgrade():
    for m in range(1, 7):
        # Compute the *whole* kernel, with independent nullspace coordinates.
        o, u, i = zeros(m), eye(m), eye(2*m)
        a = polar(o, u, u)
        d = polar(o, u, o)
        j = o.row_join(u).col_join((-u).row_join(o))
        full = polar(a, i, d)
        z = Matrix.hstack(*full.nullspace())
        assert full.rank() == 3*m and z.cols == m
        assert (-j).row_join(i)*z == zeros(2*m, m)
        gram = z.H*z
        response = j.row_join(i)*z
        assert response.H*response == 2*gram
        # Removing one diagonal correction leaves a larger kernel with
        # a conjugate pair. The midpoint is then unavoidable.
        a[m, m] = 0
        loose = polar(a, i, d)
        assert loose.rank() == 3*m-1
        x = i[:, 0] + (1+I)*i[:, m]
        y = j*x.conjugate()
        pair = Matrix.hstack(x, y).col_join(-a*Matrix.hstack(x, y))
        assert loose*pair == zeros(4*m, 2)
        plus, minus = j.row_join(i)*pair, (-j).row_join(i)*pair
        assert (plus.H*plus-minus.H*minus).trace().expand() == 0
    print('6 fixed-wire upgrades, entire low kernel and failed larger kernel')


def spectral():
    rng = np.random.default_rng(452)
    tol = 1e-8

    def sv(w):
        return np.linalg.svd(w, compute_uv=False)

    for trial in range(48):
        n = 3+trial % 4
        k = (n+1)//2 if trial % 3 else n-1
        d = 2*(n-k)
        # Random linear factors produce a shared bank independently of the stripe.
        z = rng.normal(size=(2, k, 2*n)) + 1j*rng.normal(size=(2, k, 2*n))
        m = z[0].T@z[1] + z[1].T@z[0]
        u, s, vh = np.linalg.svd(m[:n, n:])
        a = u.conj().T@m[:n, :n]@u.conj()
        g = vh.conj()@m[n:, n:]@vh.conj().T
        t = np.diag(s)
        active = np.block([[a, t], [t, g]])
        ker = np.linalg.svd(active)[2][-d:].conj().T
        turn = np.linalg.svd(ker[:n])[2].conj().T
        x, y = np.split(ker@turn, 2)
        x, y = (w/np.linalg.norm(w, axis=0) for w in (x, y))
        for w in (x, y):
            assert np.linalg.norm(w.conj().T@w-np.eye(d)) < tol
        p = (a@x)@(g@y).conj().T
        assert np.linalg.norm(p-t@y@x.conj().T@t) < tol
        c = np.sort(s[-d:]*s[-d:][::-1])[::-1]
        mid = sv(p)[:d]
        assert np.all(c.cumprod() <= mid.cumprod()*(1+tol))
        assert np.all(mid.cumprod() <= (sv(a)*sv(g))[:d].cumprod()*(1+tol))
        for exponent in (1, 1.5, 2, 3, 4, 8, np.inf):
            price = np.linalg.norm(np.sqrt(c), exponent)**2
            actual = prod(np.linalg.norm(sv(w), exponent) for w in (a, g))
            assert price <= actual*(1+tol)
    print('48 complex banks, both product comparisons and seven Schatten prices passed')


if __name__ == '__main__':
    coupling([3, 2, 1, 1], 2)
    coupling([5, 4, 3, 2, 1], 3)
    coupling([6, 5, 4, 3, 2, 1], 5)
    ties()
    conservation()
    monitor()
    upgrade()
    spectral()
