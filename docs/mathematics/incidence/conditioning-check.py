"""Exact raw permutation and stencil controls for issue 401 (SymPy 1.14)."""
from itertools import permutations

from sympy import Matrix, Rational, eye, kronecker_product, sqrt

B = Matrix.hstack(Matrix([1, -1, 0])/sqrt(2), Matrix([1, 1, -2])/sqrt(6))
assert B.T*B == eye(2)
levels = {}
for r in [1, Rational(99, 100), Rational(101, 100), 2]:
    rows = []
    for s in (1, r):
        for p in permutations([0, s, -s]):
            x = Matrix(p)
            # Centering the square is immaterial since B kills constants.
            features = (x, x.multiply_elementwise(x), x.dot(x)*x)
            rows.append(Matrix.vstack(*(B.T*z for z in features)).T)
    J = Matrix.vstack(*rows)
    a, b, c, d = 6*(1+r**2), 12*(1+r**4), 24*(1+r**6), 2*(1+r**4)
    assert J.T*J == kronecker_product(Matrix([[a, 0, b], [0, d, 0], [b, 0, c]]), eye(2))
    assert J.rank() == (4 if r == 1 else 6)
    values = (J.T*J).eigenvals()
    assert list(values.values()) == [2]*3
    levels[r] = min(values)
    print(r, J.rank(), sorted(float(x) for x in values))
assert levels[Rational(99, 100)] < levels[Rational(101, 100)] < 1 < levels[2]

for h in (1, Rational(1, 10)):
    A = Matrix([[1, y] for y in (0, h, 2*h)])
    q = Matrix([0, h**2, 4*h**2])
    residual = q - A*(A.T*A).inv()*A.T*q
    assert 6*residual.dot(residual) == 4*h**4
    print(h, residual.norm())
