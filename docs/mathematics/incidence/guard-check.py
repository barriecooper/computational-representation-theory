"""Issue 456. Exact certificates first. Optional floating point discovery via --search."""
import sys
from sympy import Matrix, Rational as Q, diag, eye, sqrt, symbols, zeros

T = Q(5, 8)
P = Matrix([[1, 0, 0, 1], [0, 1, -1, 0],
            [0, -1, 1, 0], [1, 0, 0, 1]])/2


def boxes():
    rho = Q(251, 2000)
    start = (1-2*rho)/(4-2*T**2)
    gaps = []
    for i, j, k, l in [(247, 357, 498, 193), (265, 291, 516, 174),
                       (286, 220, 536, 150), (312, 138, 560, 119),
                       (322, 37, 568, 61)]:
        g, h, u, b = Q(i, 1000), Q(j, 10000), Q(k, 1000), Q(l, 1000)
        assert start < g <= u**2 and rho-T**2*start <= h < 1
        assert (1-h)*b**2 >= h
        c = 4*g*u + Q(1, 2) + (Q(1, 2)+2*g)*b
        gap = Q(1, 4)+g-(4*g+h)*g-(1+4*g)*b*u-h*c**2/(16*g**2)
        assert gap > 0
        gaps.append(gap)
        start = g
    assert start > rho/T**2
    print('5 boxes, minimum slack', min(gaps))


def bank(c, a, d):
    return Matrix([[0, c, 1, 0], [c, a, 0, 1], [1, 0, d, 1/c], [0, 1, 1/c, 0]])


def banks():
    # Orthogonal, unnormalized port sums. Order u-, u+, v+, v-.
    U = Matrix([[1, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1], [-1, 1, 0, 0]])
    L = symbols('L', positive=True)
    M = bank(Q(1), L, L)
    assert U.T*U == 2*eye(4) and U.T*P*U == diag(0, 2, 0, 2)
    assert U.T*M.T*M*U == 2*diag(0, Matrix([[4, 2*L], [2*L, 4+L**2]]), L**2)
    opt = 2*(sqrt(5)-1)
    assert (opt*(4+opt)).expand() == 16
    assert 2+8*T**2/Q(3, 2)**2 == Q(61, 18)
    for a in (Q(1, 10000), Q(3, 2), Q(10000)):
        C = bank(Q(1), a, a)
        assert C.rank() == 3
        z = U[:, 3] if a**2 <= opt else U[:, 1]-2*a/(4+a*a)*U[:, 2]
        gain = min(a*a, 16/(4+a*a))
        assert (C*z).dot(C*z) == gain*z.dot(P*z)
        assert min(z.dot(P*z)/z.dot(z), T*T/gain) > Q(251, 2000)
    # Tilt. Ignoring the relative phase would miss the adverse sign.
    C = bank(Q(4, 5), Q(3, 2), Q(3, 2))
    k, v = Matrix([5, 0, 0, -4]), Matrix([4, 0, 0, 5])
    assert C == C.T and C.rank() == 3 and C*k == zeros(4, 1) and k.dot(v) == 0
    assert 0 < k.dot(P*k)/k.dot(k) < Q(1, 8)
    for sign in (-1, 1):
        z = 10*k+sign*3*v
        assert (C*z).dot(C*z) <= T*T*z.dot(z)
        assert sign*(8*z.dot(P*z)-z.dot(z)) > 0
    print('family Gram, both escapes and tilted phase checked')


def endpoints():
    # Zero cutoff, sharp price one, no finite multiplier.
    g = symbols('g', real=True)
    assert (eye(2)-Matrix.ones(2)+g*diag(0, 1)).det() == -1
    # Cheap null line, unit constraint prevents a global ratio implication.
    B = diag(0, Q(1, 1000), 100)
    v = Matrix([0, 1, sqrt(99)])/10
    assert (B/20+3*eye(3)/40-v*v.T).is_positive_definite
    assert (B/8-v*v.T)[1, 1] < 0
    # Unrestricted field ball, exact tie, rank-one reduction.
    C = diag(0, T, 9)
    z = Matrix([0, 1, 0])
    E = (C*z)*z.T/5
    assert E.rank() == 1 and E.norm() == Q(1, 8)
    assert ((C-E)*z).norm() == Q(1, 2)
    print('nonattainment, ratio failure and field tie checked')


def witness():
    H = diag(1, 0, 0)
    A = Matrix([[1, 1, 1], [4, 2, 1]])
    for y, z in [(1, Matrix([1, -1, 0])), (2, Matrix([1, -2, 0]))]:
        D = Matrix([[0, 0, 1], [y*y, y, 1]])
        assert D*z == zeros(2, 1) and z.dot(z) < 8
    for g, cap in [(2, Q(1, 8)), (Q(153536, 100000), Q(116186, 10**6))]:
        B = (cap-g*Q(1, 64))*eye(3)+g*A.T*A-H
        assert all(B[:i, :i].det() > 0 for i in (1, 2, 3))
    z = Matrix([1000000, -2486359, 1193698])
    assert 64*(A*z).dot(A*z) < z.dot(z)
    assert z[0]**2 > Q(1161859, 10**7)*z.dot(z)
    # Check the actual evaluator independently of the coefficient formula.
    u, v, w = z
    assert Matrix([(x+u*y)*(x+y)-x*y+v*y+w-x*x
                   for x, y in [(0, 1), (0, 2)]]) == A*z
    print('three pairs, worst damage at (1,2) in (0.1161859, 0.116186)')


def search():
    import numpy as np
    from scipy.optimize import minimize, minimize_scalar

    def objective(x):
        c, a, d, g = x
        M = np.array(bank(c, a, d), dtype=float)
        return np.linalg.eigvalsh(np.array(P, dtype=float)-g*M.T@M)[-1]+g*(5/8)**2

    for seed in [[1, 1.57, 1.57, .405], [1.4, 1, 2, .39], [.5, -1, 3, .5],
                 [1.1, 3, 0, .3], [1, 2, -2, .5]]:
        r = minimize(objective, seed, method='Nelder-Mead',
                     bounds=[(.1, 10), (None, None), (None, None), (0, 2)],
                     options={'xatol': 1e-10, 'maxiter': 5000})
        print('exploratory', r.fun, r.x, r.success)
    A = np.array([[1, 1, 1], [4, 2, 1]])

    def eig(g):
        return np.linalg.eigh(np.diag([1, 0, 0])-g*(A.T@A-np.eye(3)/64))

    r = minimize_scalar(lambda g: eig(g)[0][-1], bounds=(0, 8), method='bounded',
                        options={'xatol': 1e-13})
    z = eig(r.x)[1][:, -1]
    print('exploratory witness', r.fun, r.x, z/z[0], np.linalg.norm(A@z))


if __name__ == '__main__':
    boxes()
    banks()
    endpoints()
    witness()
    if '--search' in sys.argv:
        search()
