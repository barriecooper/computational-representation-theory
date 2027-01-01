"""Exact controls for variable meshes. Run with Python 3 from any directory."""

from fractions import Fraction as Q
from itertools import product


def masses(widths):
    return tuple((a + b) / 2 for a, b in zip(widths, widths[1:]))


def step(widths, mass, dt, state):
    """Independent reference via signed edge fluxes, with two fixed zeros."""
    field = (0, *state, 0)
    flux = [(r - l) / h for l, r, h in zip(field, field[1:], widths)]
    return tuple(u + dt * (r - l) / m
                 for u, l, r, m in zip(state, flux, flux[1:], mass))


def energy(widths, state):
    field = (0, *state, 0)
    return sum((r - l)**2 / h for l, r, h in zip(field, field[1:], widths))


def limit(widths, mass):
    return min(m / (1 / a + 1 / b)
               for m, a, b in zip(mass, widths, widths[1:]))


def check_limit(widths, mass, bound):
    assert limit(widths, mass) == bound
    pulses = [tuple(int(j == i) for j in range(len(mass))) for i in range(len(mass))]
    assert all(min(step(widths, mass, bound, z)) >= 0 for z in pulses)
    assert any(min(step(widths, mass, bound + Q(1, 1024), z)) < 0 for z in pulses)


def split_controls():
    coarse = (Q(1, 2),) * 2
    fine = (Q(1, 4), Q(1, 4), Q(1, 2))
    m = masses(fine)
    dt = Q(1, 32)
    check_limit(coarse, masses(coarse), Q(1, 8))
    check_limit(fine, m, dt)
    check_limit(fine, tuple(2*w for w in m), 2*dt)
    advance = lambda z: step(fine, m, dt, z)
    assert advance((1, 0))[1] == -advance((-1, 0))[1] == Q(1, 3)
    assert step(coarse, masses(coarse), dt, (1,)) == (Q(3, 4),)
    for u in map(Q, (-2, 0, 1)):
        z = (u/2, u)
        assert energy(coarse, (u,)) == energy(fine, z)
        assert advance(z) == (u/2, 2*u/3)
        assert advance(advance(z))[1] == u/2
    z = (Q(1), Q(-1))
    assert advance(z) != step(fine, tuple(2*w for w in m), dt, z)
    assert advance(z) == step(fine[::-1], m[::-1], dt, z[::-1])[::-1]
    unit = (Q(1, 3),) * 3
    assert advance(z) != step(unit, masses(unit), dt, z)
    # Track an approximate induced update with initial and recurrent error.
    approx, cap = z[1] + Q(1, 8), Q(1, 8)
    for j in range(6):
        defect = abs(z[0]-z[1]/2)/3
        z = advance(z)
        approx = 2*approx/3 + (-1)**j * Q(1, 100)
        cap = 2*cap/3 + defect + Q(1, 100)
        assert abs(z[1] - approx) <= cap
    print("split: 1/8 -> 1/32, hidden radius 1/3, harmonic, mass, reflection, six legs OK")


def run(a, z, first=None, common=2):
    """Execute a job. first=None selects the unconditional plan."""
    x = 1 / (32*a*(1-a))
    y = x / (1-2*a)
    log = []

    def op(tag, value):
        log.append(tag)
        return value

    x, y, l, r = [op("read", v) for v in (x, y, *z)]
    if first is None:
        op("true", True)
        k = common
    elif op("branch", op("compare", x <= Q(1, 5)) == first):
        k = 1 if first else 2
    else:
        op("fallback", True)
        k = 2 if first else 1
    scale = op("divide", Q(2, k))
    s, q = [op("sub", 1 - op("mul", scale * rate)) for rate in (x, y)]
    d = op("half", op("add", s+q)/2)
    c = op("half", op("sub", s-q)/2)
    for _ in range(k):
        l, r = (op("add", op("mul", d*l) + op("mul", c*r)),
                op("add", op("mul", c*l) + op("mul", d*r)))
    mid = (op("write", l), op("write", r))
    mean = op("transfer", op("add", l+r)/2)
    for _ in range(k):
        mean = op("mul", s*mean)
    answer = (*mid, op("write", mean))
    assert len(log) == 18 + 7*k + (1 if first is None else 2 + log.count("fallback"))
    return answer, log


def reference(a, z):
    lengths = (a, 1-2*a, a)
    for j in range(4):
        z = step(lengths, masses(lengths), Q(1, 64), z)
        if j == 1:
            mid = z
    return (*mid, sum(z)/2)


def replay():
    examples = [Q(1, 6), Q(3, 16), Q(1, 5), Q(1, 4)]
    for a in examples:
        lengths = (a, 1-2*a, a)
        check_limit(lengths, masses(lengths), a*(1-2*a)/2)
        x = 1 / (32*a*(1-a))
        errors = []
        for u, v in product((-1, 0, 1), repeat=2):
            z = (Q(u+v), Q(u-v))
            truth = reference(a, z)
            for first in (None, False, True):
                ans, log = run(a, z, first)
                err = max(abs(r-s)/w for r, s, w in zip(ans, truth, (5, 5, 1)))
                assert err <= Q(31, 625)
                if first is None:
                    assert ans == truth
            fast, _ = run(a, z, common=1)
            errors.append(max(abs(r-s)/w for r, s, w in zip(fast, truth, (5, 5, 1))))
        assert max(errors) == x*x*(2-4*x+x*x)
        assert (max(errors) <= Q(31, 625)) == (x <= Q(1, 5))
        print("outer", a, "rate", x, "one per half worst", max(errors))

    for easy, hard in [(1, 3), (2, 4), (4, 1)]:
        jobs = [Q(1, 4)]*easy + [Q(1, 6)]*hard
        def bill(first):
            setup = 2*(10 + (1 if first is None else 4))
            return setup + sum(len(run(a, (0, 1), first)[1]) for a in jobs)
        fixed = bill(None)
        table = min(bill(True), bill(False))
        assert fixed == 22 + 33*(easy+hard)
        assert fixed - table == 7*easy - (6+easy+hard+min(easy, hard))
        print("jobs", easy, hard, "common", fixed, "easy/hard first", bill(True), bill(False))


if __name__ == "__main__":
    split_controls()
    replay()
