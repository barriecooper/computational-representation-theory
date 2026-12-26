"""Exact independent replay of the ordered determinants and monomial coverage."""
from itertools import combinations_with_replacement

from sympy import Matrix, diag, eye, symbols, zeros


d, a, x, y, z = symbols("d a x y z")
M = Matrix([[a, 0, x, 0, 0], [0, a, 0, y, 0], [0, 0, 0, -z, y],
            [0, 0, z, 0, -x], [z, 0, -y, x, 0]])
N = zeros(10)
N[:5, 5:] = M
T = d * eye(10) + N
assert N*N == zeros(10)
assert Matrix.hstack(*(T.diff(v).reshape(100, 1) for v in (d, a, x, y, z))).rank() == 5
tests = [((1, 2, 3), (1, 2, 3), d**3),
         ((1, 4, 5), (8, 9, 10), x**3),
         ((2, 3, 5), (8, 9, 10), -y**3),
         ((3, 4, 5), (6, 8, 9), z**3),
         ((1, 2, 3), (6, 7, 3), a*a*d),
         ((1, 2, 4), (6, 7, 10), -a*a*x),
         ((1, 2, 3), (6, 7, 10), a*a*y),
         ((1, 2, 3), (6, 7, 9), -a*a*z),
         ((1, 2, 3), (1, 7, 3), a*d*d)]
for rows, cols, expected in tests:
    actual = T.extract([i-1 for i in rows], [i-1 for i in cols]).det()
    print(rows, cols, actual)
    assert actual == expected

for k in (8, 9, 10):
    survivors = []
    for word in combinations_with_replacement("adxyz", k):
        if any(word.count(v) >= 3 or (word.count("a") >= 2 and v in word)
               for v in "dxyz"):
            continue
        survivors.append("".join(word))
    print(k, survivors)
    if k == 8:
        assert len(survivors) == 6
    if k == 9:
        assert survivors == ["a"*9, "addxxyyzz"]
    if k == 10:
        assert survivors == ["a"*10]


def replay(t):
    """Exact shear on each basis member, including t=1."""
    unit = eye(t)
    S = zeros(t)
    for i in range(1, t):
        S[i, 0] = 1
    for eps in (2, -3):
        U, V = unit - S / eps, unit + S / eps
        assert U * V == V * U == unit
        for i in range(t):
            target = unit.copy() if i == 0 else zeros(t)
            if i:
                target[i, 0] = 1
                target[i, i] = eps
            assert U * diag(*target.diagonal()) * V == target


def parity(t):
    """Rebuild the check columns by solving two equations on the data."""
    from itertools import combinations
    from sympy import Poly

    data = symbols(f"v2:{t}")
    labels = Matrix([range(t)])
    checks = Matrix.ones(1, t).col_join(labels)
    v = Matrix(data)
    code = (-(checks[:, :2].inv() * checks[:, 2:] * v)).col_join(v)
    assert checks * code == zeros(2, 1)
    block = zeros(t)
    block[0, 0] = block[1, 1] = a
    for i in range(2, t):
        for j in range(t):
            block[i, j] = j**(i-2) * code[j]
    for j in range(2, t):
        assert block.extract([0, 1, 2], [0, 1, j]).det() == a*a*data[j-2]
    rows = []
    for cols in combinations(range(t), 3):
        p = Poly(block.extract([2, 3, 4], cols).det(), *data)
        rows.append([p.coeff_monomial(i*j*l)
                     for i, j, l in combinations_with_replacement(data, 3)])
    m = Matrix(rows)
    assert m.rows == m.cols == m.rank()
    print("t, independent data cubics", t, m.rows)


for size in (1, 2, 5, 6, 7):
    replay(size)
    if size >= 5:
        parity(size)
