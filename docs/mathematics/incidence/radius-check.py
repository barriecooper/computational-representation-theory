"""Exact design brackets and independent sample controls. Run with Python 3.10+."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q

getcontext().prec = 85


def decimal(q):
    return D(q.numerator) / D(q.denominator)


def bracket(test):
    """Clip an increasing zero to [0,1], including zeros outside the interval."""
    lo, hi = Q(0), Q(1)
    if test(lo) >= 0:
        return lo, lo
    if test(hi) <= 0:
        return hi, hi
    for _ in range(200):
        mid = (lo + hi) / 2
        if test(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert test(lo) <= 0 <= test(hi)
    return lo, hi


def choose(n, M, H, delta, target):
    """For positive rational data return a certified interval and a feasible radius."""
    assert n >= 2 and M >= 1 and H > 0 and delta > 0
    floor = bracket(lambda x: n*M**3*x**(n-1) - 1)
    crossing = bracket(lambda x: H*x**(2*n-1) - delta*(1-x))
    turning = bracket(lambda x: n*H*x**(2*n-2) - (n-2)*delta)
    lo, hi = map(max, zip(floor, crossing, turning))
    if not lo:
        raise ArithmeticError("increase bisection depth")

    def bound(x, y):
        return max(H*x**n + delta/y**(n-2), delta/y**(n-1))

    lower, upper = bound(lo, hi), bound(hi, lo)
    assert n*M**3*hi**(n-1) >= 1 and lower <= bound(hi, hi) <= upper
    verdict = "yes" if upper <= target else "no" if lower > target else "unresolved"
    print(f"n={n} M={M} delta={delta} target={target} {verdict}",
          f"r~{decimal(hi):.16g} risk~{decimal(upper):.16g}",
          f"widths {decimal(hi-lo):.2E}, {decimal(upper-lower):.2E}")
    return hi, lower, upper, floor, crossing, turning, verdict


def decisions():
    tiny = Q(1, 10**12)
    x, _, high, floor, b, a, answer = choose(2, 1000, 1, tiny, 2*Q(1, 10**8))
    assert answer == "yes" and b[0] > max(floor[1], a[1])
    assert floor[0] <= Q(1, 2*10**9) <= floor[1] and tiny*2*10**9 == Q(1, 500)
    y, _, _, _, _, _, answer = choose(2, 1000, 1, tiny/1000**2, tiny)
    assert y < x and answer == "no"
    _, _, upper, f, b, a, _ = choose(3, 1, 1, Q(2), Q(3))
    assert a[0] > max(f[1], b[1]) and upper < 2/b[1]**2
    _, low, high, f, b, a, _ = choose(2, 1, 1, Q(1, 100), Q(1, 4))
    assert f[0] > max(b[1], a[1]) and low <= Q(26, 100) <= high
    return decimal(x)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def evaluate(coeffs, z):
    v = (0, 0)
    for c in reversed(coeffs):
        v = add(mul(v, z), (c, 0))
    return v


def samples(r, roots, f, g, errors, scale, truth, expected):
    """Direct Horner products, register noise, then a dense inverse transform."""
    readings = []
    for w, e in zip(roots, errors, strict=True):
        z = mul((r, 0), w)
        operands = [mul((scale, 0), evaluate(p, z)) for p in [f, g]]
        readings.append(add(mul(*operands), e))
    losses = []
    for k, c in enumerate(truth):
        total = (0, 0)
        for w, y in zip(roots, readings):
            for _ in range(k):
                y = mul(y, (w[0], -w[1]))
            total = add(total, y)
        den = len(roots)*scale**2*r**k
        losses.append(((total[0]/den-c)**2 + (total[1]/den)**2).sqrt())
    assert abs(max(losses)-expected) < D("1e-70")
    print("observed maximum", format(max(losses), ".16g"))


def pair_controls():
    """Binary64 product and interpolation checks, with unit radius and tail cap."""
    from cmath import sqrt

    def close(x, y):
        assert abs(x-y) < 1e-13, (x, y)

    u = 1
    for v, delta in [(1j, 0), (1j, .25), (-.8+.6j, 0), (-1, .25)]:
        s, d = u+v, abs(u-v)
        phase = -s/abs(s) if s else 1
        losses = []
        for k, t in enumerate([delta/d, phase*delta/d]):
            # Add a constant- or slope-aligned line to the monic node polynomial.
            a, b = ((u*v*(1+2*t), -s*(1+t)) if k == 0 else
                    (u*v-t*s, -s+2*t))
            q = sqrt(b*b-4*a)
            roots = ((-b+q)/2, (-b-q)/2)
            close(roots[0]*roots[1], a)
            close(-sum(roots), b)
            for sign in [1, -1]:
                y, w = [sign*(x-roots[0])*(x-roots[1]) for x in (u, v)]
                close(abs(y), delta)
                close(abs(w), delta)
                intercept, slope = (u*w-v*y)/(u-v), (y-w)/(u-v)
                close(intercept, sign*(a-u*v))
                close(slope, sign*(b+s))
                # Erase with the analytic perturbation, independently of root evaluation.
                def noise(x):
                    return -sign*t*((2*u*v-s*x) if k == 0 else (2*x-s))

                close(y+noise(u), 0)
                close(w+noise(v), 0)
                close((intercept, slope)[k], sign*(2*t*u*v if k == 0 else 2*t))
            losses.append(abs((a, b)[k]))
        close(losses[0], 1+2*delta/d)
        close(losses[1], abs(s)+2*delta/d)
        if v == 1j:
            assert losses[1] > losses[0]
            close(losses[1], 2**.5*(1+delta))
        else:
            close(max(losses), 1+delta)
        print("pair", v, delta, "constant and slope", *losses)


def controls():
    r = decisions()
    pair = [(1, 0), (-1, 0)]
    for eta in [D("1e-6"), D("1e-12")]:
        samples(r, pair, [1, 1], [1, 1], [(eta, 0), (-eta, 0)], 1000,
                [1, 2], max(r*r, eta/10**6/r))
    # z(z-1) times -(1+z+z²) gives z-z⁴. Erase its samples with one character.
    t = D(3).sqrt()/2
    triple = [(1, 0), (D("-.5"), t), (D("-.5"), -t)]
    r = D(".75")
    d = r*(1-r**3)
    samples(r, triple, [0, -1, 1], [-1, -1, -1],
            [mul((-d, 0), w) for w in triple], 1, [0, 1, 0], D(1))
    pair_controls()
    for x in [5e-10, 1e-4]:
        print("binary64 slope error", x, abs(((1+x)**2-(1-x)**2)/(2*x)-2))


if __name__ == "__main__":
    controls()
