"""Exact controls for wire quotients over F₂. Run with assertions enabled."""

from itertools import product


# Coefficients of 1 and ε modulo ε².
zero, one, eps = (0, 0), (1, 0), (0, 1)


def add(x, y):
    return x[0] ^ y[0], x[1] ^ y[1]


def mul(x, y):
    return x[0] & y[0], (x[0] & y[1]) ^ (x[1] & y[0])


def values(t, wire):
    x, y, z, a, b, c = wire
    a = mul(t, a)

    def dot(i, j, k):
        return add(add(mul(x, i), mul(y, j)), mul(z, k))

    return dot(a, b, c), dot(c, add(a, c), b)


def polar(t, v, w):
    # Both quadratics vanish at zero. Compute by differences of values.
    total = tuple(map(add, v, w))
    return tuple(add(add(p, q), r) for p, q, r in
                 zip(values(t, total), values(t, v), values(t, w)))


def cubic():
    bits = list(product(range(2), repeat=6))
    states = [tuple((i, 0) for i in v) for v in bits]
    x = (one, zero, zero, zero, zero, zero)
    y = (zero, zero, zero, one, zero, zero)
    last = (zero, zero, zero, zero, zero, one)
    null = (zero,) * 6

    for (i, j, k, a, b, c), v in zip(bits, states):
        # The two original CubicBank outputs at the coordinate projections.
        assert values(one, v) == (((i*a + j*b + k*c) % 2, 0),
                                  ((i*c + j*(a+c) + k*b) % 2, 0))

    def radical(t, count):
        return {v for v in states if all(
            polar(t, v, w)[:count] == (zero,) * count for w in states)}

    ordinary, special = radical(one, 1), radical(zero, 1)
    common = radical(zero, 2)
    assert ordinary == {null}
    assert special == {null, x, y, tuple(map(add, x, y))}
    assert polar(zero, x, last) == (zero, one)
    assert common == {null, y}
    for correction in bits:
        lift = tuple(zip((0, 0, 0, 1, 0, 0), correction))
        assert polar(eps, lift, x)[0] == eps
    print("first polar radical sizes at 1 and 0", len(ordinary), len(special))
    print("common radical size at 0", len(common), "lifts detected", len(bits))


def hypotheses():
    # A(t)(a,b) = a + t b sees the fixed second pin but admits moving lifts.
    assert add(zero, mul(eps, one)) == eps
    repairs = {(u, v) for u, v in product(range(2), repeat=2)
               if add((0, u), mul(eps, (1, v))) == zero}
    assert repairs == {(1, 0), (1, 1)}
    multiples = {mul(eps, x) for x in product(range(2), repeat=2)}
    assert multiples == {zero, eps} and one not in multiples
    print("removable derivative corrections", len(repairs), "epsilon nonunit")


def installation():
    # V consists of two binary pairs. Only the first pair varies on W.
    plane = list(product(range(2), repeat=2))
    origin = (0, 0)
    first, second, both = (1, 0), (0, 1), (1, 1)

    def pairing(v, w):
        (a, b), (p, q) = v
        (c, d), (r, s) = w
        return (a*r + b*s + c*p + d*q) % 2

    assert all(pairing((x, origin), (y, origin)) == 0 for x in plane for y in plane)
    tariff = {first: 2, second: 3, both: 4}
    bills, kernels = {}, {}
    for flags in product(range(2), repeat=len(tariff)):
        menu = tuple(p for p, buy in zip(tariff, flags) if buy)
        bills[menu] = sum(tariff[p] for p in menu)
        # Installed labels are jointly available on the same supplied state.
        transcript = {x: tuple(pairing((x, origin), (origin, p)) for p in menu)
                      for x in plane}
        kernels[menu] = {x for x in plane if transcript[x] == transcript[origin]}
        assert (len(set(transcript.values())) == len(plane)) == (kernels[menu] == {origin})

    assert kernels[first, second] == {origin}
    assert kernels[first,] == {origin, second}  # dropping a separating effect
    prices = [min(bills[m] for m in bills if x not in kernels[m]) for x in tariff]
    joint = min(bills[m] for m in bills if kernels[m] == {origin})
    assert prices == [2, 3, 2] and max(tariff.values()) == 4 < joint == 5
    print("single exposure prices", prices, "joint price", joint)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the assertions.")
    cubic()
    hypotheses()
    installation()
