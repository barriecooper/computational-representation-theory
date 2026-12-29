"""Independent controls for approximate polar safety. Run without -O.

SymPy uses exact complex arithmetic. The last two tests are numerical,
using complex128 and a fixed NumPy seed. No file, network or solver input.
"""
from itertools import combinations_with_replacement

import numpy as np
from sympy import I, Matrix, Rational as Q, diag, eye, sqrt, zeros


def block(a, b, d):
    return a.row_join(b).col_join(b.T.row_join(d))


def turn(m):
    return zeros(m).row_join(eye(m)).col_join((-eye(m)).row_join(zeros(m)))


def sq(x):
    return (x.H*x)[0].expand()


def expensive(v):
    n = v.rows//2
    return sq(v[n:, :] - turn(n//2)*v[:n, :])/2


def price(v):
    return 2 + 8*expensive(v)/sq(v)


def cone():
    j, i = turn(2), eye(4)
    m = block(i, j, i)
    assert m.rank() == 4 and m*m == 2*m
    x = i[:, 0]
    lo, hi = (x.col_join(s*j*x)/sqrt(2) for s in (1, -1))
    assert m*lo == zeros(8, 1) and m*hi == 2*hi
    for t in (Q(0), Q(1, 2), sqrt(2), Q(2)):
        v = sqrt(1-t*t/4)*lo + t*hi/2
        assert sq(v) == 1 and sq(m*v) == t*t and price(v) == 2+2*t*t
    # Norm-radius extremizer. A real reflection sends the witness to hi.
    t, err = Q(1, 2), Q(1, 8)
    z = t + err
    v = sqrt(1-z*z/4)*lo + z*hi/2
    d = v-hi
    h = (eye(8) - 2*d*d.T/sq(d)).expand()
    assert (h*h).expand() == eye(8) and (h*v).expand() == hi
    assert sq((m-err*h)*v) == t*t and price(v) == Q(89, 32)
    # At a cutoff tie the entire upper space enters. Just below, it leaves.
    assert (m + err*(eye(8)-m/2)).eigenvals() == {err: 4, 2: 4}
    # Residual cone is not a linear space.
    assert all(sq(m*u)*4 <= sq(u) for u in (lo+hi/4, -lo+hi/4))
    assert sq(m*(hi/2))*4 > sq(hi/2)
    print('signed cone, tie and sharp ball', price(v))


def selected():
    for n in (2, 4, 6):
        j, i = turn(n//2), eye(n)
        c, s = Q(3, 5), Q(4, 5)
        m = block(c*i, i, c*i)
        plane = i.col_join(-c*i+s*j)
        low = i.col_join(-i)
        for f, gain, loss in [(plane, s, 6-4*s), (low, 1-c, 6)]:
            gram = f.H*f
            assert (m*f).H*m*f == gain**2*gram
            r = (-j).row_join(i)*f
            assert 2*gram+4*r.H*r == loss*gram
        assert m.rank() == 2*n and (1-c) < s < (1+c)
    print('selected plane at 4/5 passes, actual low band costs 6')


def upgrade():
    # Exact whole-space positivity of M* M - gain^2 P_exp, not sampling.
    for m in range(1, 5):
        u, o = eye(m), zeros(m)
        j, i = turn(m), eye(2*m)
        read = (-j).row_join(i)
        proj = read.T*read/2
        a = block(o, u, Q(3, 2)*u)
        d = block(Q(3, 2)*u, u, o)
        bank = block(a, i, d)
        z = Matrix.hstack(*bank.nullspace())
        assert z.cols == m and read*z == zeros(2*m, m)
        assert (bank.T*bank-Q(9, 4)*proj).is_positive_semidefinite
        assert 2+8*((Q(1, 2)+Q(1, 64))/Q(3, 2))**2 < 3
        # Old exact lift. Combine its kernel with an expensive weak direction.
        old = block(block(o, u, u), i, block(o, u, o))
        v = i[:, m].col_join(-i[:, 0])
        assert sq(old*v) == 1 and price(v) == 10
        w = v + i[:, 0].col_join(-i[:, m])
        assert sq(old*w)*4 == sq(w) and price(w) == 6
    print('four half-port redesigns pass, old upgrade fails at the cutoff')


def returns():
    swap = Matrix([[0, 1], [1, 0]])
    for scale in (Q(1, 10), 16, 64):
        a, d = -swap, diag(-scale, 0)
        r = d*a
        assert r*r == zeros(2) and r.rank() == 1 and r*r.T != r.T*r
        m = block(a, eye(2), d)
        assert m.rank() == 4
        if scale < 1:
            lower = Q(9, 31)
            assert (m.H*m-lower**2*eye(4)).is_positive_definite
            assert 2+8*((Q(1, 16)+Q(1, 64))/lower)**2 < 3
        else:
            v = Matrix([scale, 1, 1, scale])
            assert sq(m*v) == 1 and price(v) > 9
            assert sq(m*v) < (Q(1, 16)-Q(1, 64))**2*sq(v)
    print('same nilpotent return class changes robust guard decision')


def spectra(rng):
    # Arbitrary symmetric pure blocks, including complex coefficients.
    for t in range(72):
        n = 2*(1+t % 4)
        i = np.eye(n)
        j = np.array(turn(n//2), dtype=float)
        a, d = rng.normal(size=(2, n, n)) + 1j*rng.normal(size=(2, n, n))
        m = np.block([[a+a.T, i], [i, d+d.T]])
        h = np.block([[6*i, 4*j], [-4*j, 6*i]])
        _, s, vh = np.linalg.svd(m)
        v = vh.conj().T[:, ::-1]
        r = v.conj().T@h@v
        assert abs((r.diagonal()-6)@(s[::-1]**2)) < 1e-8
        assert np.linalg.eigvalsh(r[:n, :n])[-1] >= 6-1e-9
        # Independent random planes. Test the certified margin for each.
        q = np.linalg.qr(rng.normal(size=(2*n, n))+1j*rng.normal(size=(2*n, n)))[0]
        loss = np.linalg.eigvalsh(q.conj().T@h@q)[-1]
        assert 6-loss <= 4*np.linalg.norm(m@q, 2)+1e-9
    print('72 complex symmetric banks, weighted traces and band checks')


def survey(rng):
    n = 8
    z = np.exp(2j*np.pi*np.arange(9)/9)
    i, j = np.eye(4), np.array(turn(2), dtype=float)
    delta = 1/512
    for b, other in ((j, i), (i, j)):
        # Recover from raw polynomial values, independent of quadratic lookup.
        m = np.block([[i, b], [b.T, i]])
        values = {}

        def read(x):
            key = tuple(x)
            if key not in values:
                # Two paired products and their product in a third register.
                w = x[:4]+b@x[4:]
                g = [(w[h]+1j*w[h+1])*(w[h]-1j*w[h+1])/2 for h in (0, 2)]
                raw = 1+z*x.sum()+z**2*sum(g)+z**4*g[0]*g[1]
                # One origin reading repeated in software.
                noise = delta*np.exp(2j*np.pi*rng.random(9 if x.any() else 1))
                values[key] = np.mean(z**7*(raw+noise))
            return values[key]

        est = np.zeros((n, n), dtype=complex)
        zero = read(np.zeros(n))
        for u, v in combinations_with_replacement(range(n), 2):
            a, d = np.eye(n)[[u, v]]
            est[u, v] = est[v, u] = read(a+d)-read(a)-read(d)+zero
        assert 1+9*(len(values)-1) == 397
        assert 0 < np.linalg.norm(est-m, 2) < 1/16
        assert np.linalg.norm(est-np.block([[i, other], [other.T, i]]), 2) > 1
    # A repeated square through three slots reaches the degree bound.
    assert abs(np.mean(z**7*z**8)) < 1e-12
    # Distinct degrees 2 and 8 coincide with just six phases.
    short = np.exp(2j*np.pi*np.arange(6)/6)
    assert np.max(abs(short**2-short**8)) < 1e-12
    print('two noisy 397-reading surveys and six-phase alias control')


if __name__ == '__main__':
    cone()
    selected()
    upgrade()
    returns()
    generator = np.random.default_rng(454)
    spectra(generator)
    survey(generator)
