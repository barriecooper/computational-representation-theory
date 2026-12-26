"""Exact independent replay of the ordered determinants and monomial coverage."""
from itertools import combinations_with_replacement

from sympy import Matrix, eye, symbols, zeros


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
    if k == 9:
        assert survivors == ["a"*9, "addxxyyzz"]
    if k == 10:
        assert survivors == ["a"*10]
