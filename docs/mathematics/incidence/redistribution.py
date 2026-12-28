"""Reproduce the paired prices and binary meter. Python 3, standard library."""
from cmath import exp, pi
from fractions import Fraction as Q
from itertools import combinations, permutations, product

from overlap import rank


def assemble(a, b, d):
    assert a == list(map(list, zip(*a))) and d == list(map(list, zip(*d)))
    return [x+y for x, y in zip(a, b)] + [list(x)+y for x, y in zip(zip(*b), d)]


def eye(values):
    return [[v if i == j else 0 for j in range(len(values))] for i, v in enumerate(values)]


def prices():
    count = 0
    for r in range(2, 9):
        for k in range((r+1)//2, r):
            d = 2*(r-k)
            for values in (list(range(r, 0, -1)), [2**(i//2) for i in reversed(range(r))]):
                # Compare every choice of d active directions and every matching,
                # even without the symmetry condition on the permutation.
                tail = values[-d:]
                costs = [x*y for x, y in zip(tail, reversed(tail))]
                for chosen in combinations(values, d):
                    for other in permutations(chosen):
                        c = [x*y for x, y in zip(chosen, other)]
                        assert max(c) >= max(costs) and sum(c) >= sum(costs)
                        count += 1
                a, b, private = eye([0]*r), eye(values), eye([0]*r)
                for i in range(r-d, r):
                    j = 2*k-1-i
                    a[i][j] = Q(2, 3)
                    private[i][j] = values[i]*values[j]/a[i][j]
                assert rank(assemble(a, b, private)) == 2*k
                assert max(map(max, private))*Q(2, 3) == max(costs)
                # Frobenius optimizer, using squares to stay rational
                f = eye([0]*r)
                for i in range(r-d, r):
                    j = 2*k-1-i
                    f[i][j] = values[i]*values[j]
                assert rank(assemble(f, eye([v*v for v in values]), f)) == 2*k
                assert sum(x*x for row in f for x in row) == sum(x*x for x in costs)
    print(count, 'matchings compared')


def coordinates():
    for d, copies in product((2, 4, 8), (1, 2, 3)):
        n = d*copies
        # Walsh sign matrix tensored with an all-ones matrix
        a = [[(-1)**bin((i//copies) & (j//copies)).count('1')
              for j in range(n)] for i in range(n)]
        price = Q(d, n*n)
        private = [[x*price for x in row] for row in a]
        assert rank(assemble(a, eye([1]*n), private)) == 2*n-d
    for i in range(42):
        e = Q(i, 100)
        h = e+2
        t = (1-e*h)/2
        a = [[1, 1], [1, -1]]
        assert rank(assemble(a, [[1, e], [h, 1]], [[t, -t], [-t, -t]])) == 2
        assert 2*t + e*h == 1
        if i == 10:
            assert e*h < Q(39, 100) < t == Q(79, 200)
    for l in (10, 100, 1000):
        assert rank([[1, Q(1, l)], [l, 1]]) == 1
    assert rank([[1, 0], [0, 1]]) == 2
    print('9 identity prices, 42 prefix certificates and escaping rank-one tables')


def reference(v):
    x, y, z, w = v
    first, second = x+w, y+z
    registers = first*(first+second), first*second
    return registers[1]


def one(v, s):
    # Factor the rank-two quadratic over the reals.
    x, y, z, w = v
    u, t = x+(z+w)/(2*s), y+(z-w)/(2*s)
    return s/2*(u+(1+2**0.5)*t)*(u+(1-2**0.5)*t)


def two(v):
    x, y, z, w = v
    return x*z+y*w


def measure(f, noise=0):
    basis = list(zip(*eye([1]*4)))
    zero = (0,)*4
    store = {zero: f(zero)+noise}
    phases = [exp(2j*pi*i/5) for i in range(5)]

    def read(v):
        samples = [tuple(a*r for a in v) for r in phases]
        for i, point in enumerate(samples):
            if point not in store:
                store[point] = f(point)+noise*((1j)**i)
        return sum(store[p]*r**3 for p, r in zip(samples, phases))/5

    c = [[read(tuple(a+b for a, b in zip(x, y)))-read(x)-read(y)+read(zero)
          for y in basis] for x in basis]
    assert len(store) == 71
    return c, max(abs(store[(0, 0, 2*r, 0)]) for r in phases)


def experiment():
    axes = [(1, 0), (0, 1)]
    readings = {x+z: reference(x+z) for x, z in product(axes+[(0, 0)], repeat=2)}
    assert len(readings) == 9
    for i, x in enumerate(axes):
        for j, z in enumerate(axes):
            assert readings[x+z]-readings[x+(0, 0)]-readings[(0, 0)+z]+readings[(0,)*4] == (i == j)
    for f, delta, cap in [(two, 0, 0), (reference, 1, 1)] + [
            (lambda v, s=s: one(v, s), s, 1/(2*s)) for s in (1, 0.5, 0.25, 1/64)]:
        c, peak = measure(f)
        noisy, _ = measure(f, 0.001)
        assert max(abs(noisy[i][j]-c[i][j]) for i, j in product(range(4), repeat=2)) <= 0.00400001
        for i, j in product(range(2), repeat=2):
            assert abs(c[i][j+2]-(i == j)) < 1e-10
        for start, expected in ((0, delta), (2, cap)):
            assert abs(max(abs(c[start+i][start+j]) for i, j in product(range(2), repeat=2))-expected) < 1e-10
        if f is not reference:
            assert abs(peak-2*cap) < 1e-10
    # A mixed contrast hides overdrive. Clipping first spoils it.
    def clipped(v):
        raw = one(v, 0.5)
        return raw/max(1, abs(raw))

    assert abs(measure(clipped)[0][0][2]-1) > 0.7
    # A degree-four rival with a different phase count can alias.
    assert abs(sum(exp(2j*pi*j/2)**(4-2) for j in range(2))/2-1) < 1e-10
    print('9 shared reference values, 71 candidate values, noise, overdrive, aliasing')


if __name__ == '__main__':
    prices()
    coordinates()
    experiment()
