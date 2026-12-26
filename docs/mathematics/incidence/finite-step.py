"""Exact eight-reading replay. Run with Python and SymPy 1.14."""
from sympy import Matrix, Rational as Q, sqrt, simplify

delta = Q(1, 10)
ys = (0, 1, 1, 2)


def mixed(x, y, t, c, b, e=0, intercept=0, slope=0):
    q = c*t + b*t**2 + e*t**3
    first = (x + q*y)*(x + y)
    second = x*y
    return first - (1 + q)*second + t*(intercept + slope*y)


def sample(steps, *args):
    return Matrix([mixed(0, y, t, *args) for t in steps for y in ys])


def test(steps, bias, cubic=0):
    t = steps[0]
    # Project the actual unit-slope signal off the two readout slots.
    affine = Matrix([[s, s*y] for s in steps for y in ys])
    signal = sample(steps, 1, 0)
    fit = (affine.T*affine).inv()*affine.T*signal
    v = signal - affine*fit
    radius = simplify(bias + cubic*t**2 + delta/v.norm())
    # Slopes straddle zero. Drift cancels the bias. Affine slots cancel
    # the remaining fitted component. Opposite noises give identical data.
    for sign in (-1, 1):
        c = sign*radius
        b = -sign if steps[1] == t else 0
        e = -sign*cubic
        drift = -sign*delta/v.norm()*fit
        raw = sample(steps, c, b, e, *drift)
        assert simplify(raw.norm() - delta) == 0
        assert (raw - sign*delta*v/v.norm()).applyfunc(simplify).is_zero_matrix
    print(steps, float(radius), "separates" if 2*radius < Q(1, 5) else "ambiguous")
    return radius


t = sqrt(delta/sqrt(2))
assert test((t, t), t) > delta
assert test((1, -1), 0) < delta
assert test((1, -1), 0, 1) > delta
