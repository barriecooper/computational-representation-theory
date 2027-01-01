"""Exact mixed-cover search and independent replays for the open shift.

From the repository root run python3 -B docs/mathematics/incidence/frame-check.py.
Only the small sides use exhaustive search. Each state keeps one optimal
completion for every exact moving volume, including dominated prices.
"""

from fractions import Fraction
from functools import cache
from itertools import product
from math import isqrt


def sites(n):
    for t in range(n):
        for i in range(n):
            yield i, t


def predecessor(i, t):
    return (i - 1, t - 1) if i and t else None


def search(n):
    """Index complete rectangles by their earliest uncovered site."""
    factors = [tuple(i for i in range(n) if mask >> i & 1)
               for mask in range(1, 1 << n)]
    choices = [[] for _ in range(n * n)]
    for moving, cols, times in product((False, True), factors, factors):
        if len(cols) * len(times) > n:
            continue
        patch = frozenset(((u + t) % n if moving else u, t)
                          for u, t in product(cols, times))
        mask = sum(1 << (i + n*t) for i, t in patch)
        cost = 1 + sum(predecessor(*x) not in patch for x in patch)
        first = (mask & -mask).bit_length() - 1
        choices[first].append((mask, len(patch) if moving else 0, cost, patch))

    @cache
    def solve(left):
        if not left:
            return {0: (0, ())}
        best = {}
        for mask, volume, cost, patch in choices[(left & -left).bit_length() - 1]:
            if left & mask != mask:
                continue
            for m, (p, plan) in solve(left ^ mask).items():
                if m+volume not in best or cost+p < best[m+volume][0]:
                    best[m+volume] = (cost+p, ((bool(volume), patch),) + plan)
        return best

    opt = solve((1 << (n*n)) - 1)
    print("side", n, "candidate fibres", sum(map(len, choices)),
          "states", solve.cache_info().currsize)
    print("exact volume", [opt[m][0] for m in range(n*n+1)])
    return opt


def replay(n, plan):
    """Reconstruct the open history in time order with local and incoming reads."""
    k = isqrt(n)
    owner = {}
    for label, (moving, patch) in enumerate(plan):
        assert 0 < len(patch) <= n
        cols = {(i-t) % n if moving else i for i, t in patch}
        times = {t for _, t in patch}
        assert len(cols)*len(times) == len(patch)
        for x in patch:
            assert x not in owner
            owner[x] = label
    assert set(owner) == set(sites(n))
    incoming = volume = 0
    gates, local = {}, {}
    for i, t in sites(n):
        x = (i, t)
        label = owner[x]
        moving = plan[label][0]
        volume += moving
        u = (i-t) % n
        if moving:
            assert ((u+t) % n, t) == x
        sender = predecessor(i, t)
        if sender is None:
            incoming += 1
            word = 7*(n+i-t)+3
        else:
            assert (sender[0]-sender[1]) % n == u
            if owner[sender] != label:
                incoming += 1
                local[label, sender] = gates[sender][0]
            word = local[label, sender]
        local[label, x] = word
        gates[x] = word, (2*i+3*t) % 4 < 2
    assert gates == {x: (7*(n+x[0]-x[1])+3, (2*x[0]+3*x[1]) % 4 < 2)
                     for x in sites(n)}
    if n > 1:
        # A periodic read from the previous row would return the wrong word.
        assert gates[0, 1][0] != gates[n-1, 0][0]
        tag = gates[0, 0][1]
        altered = gates[0, 0][0], not tag
        assert altered[0] == gates[0, 0][0] and altered != gates[0, 0]
    price = len(plan) + incoming
    assert price >= 3*n-1 and k*price >= 2*(n*n-volume)
    assert k <= 2 or not volume or price+volume > 2*k*n
    return price, volume


def exhaustive(n, expected):
    opt = search(n)
    assert [opt[m][0] for m in range(n*n+1)] == expected
    for m, (p, plan) in opt.items():
        assert replay(n, plan) == (p, m)
    frontier = [min(expected[:m+1]) for m in range(n*n+1)]
    print("at most", frontier)
    if n == 4:
        assert frontier[7:9] == [16, 15]
        assert min(p+m for m, p in enumerate(expected)) == 16
        parity = {}
        for i, t in sites(n):
            key = (t >= 2, (i-t) % 2 if t >= 2 else i//2)
            parity.setdefault(key, set()).add((i, t))
        assert replay(n, [(m, cells) for (m, _), cells in parity.items()]) == (15, 8)


def execute(k, q):
    """Compare first-hit point lookups with a row stream and a column sweep."""
    n, cut = k*k, q*k
    table, point, stream = {}, 0, 0
    for t in range(n):
        suffix = t >= cut
        stream += 1
        for i in range(n):
            point += 1
            if t < cut:
                key = (False, i//k, t//k)
                point += 2
                stream += 2
            else:
                point += 1  # fallback test
                key = (True, (i-t) % n)
                assert (key[1]+t) % n == i
                point += 2
                running = (-t) % n if i == 0 else (running+1) % n
                stream += 1
                assert suffix and key == (True, running)
            table.setdefault(key, set()).add((i, t))
    for u in range(n):
        i = (u+cut) % n
        for t in range(cut, n):
            assert (i, t) in table[True, u]
            if t and not i:
                assert predecessor(i, t) is None
            i = (i+1) % n
    price, volume = replay(n, [(key[0], patch) for key, patch in table.items()])
    assert volume == n*(n-cut)
    assert price == (2*n*q + 3*n-cut-1 if q < k else 2*k*n)
    assert point == 3*n*n+volume and stream == n+2*n*n-volume
    if 1 <= q <= k-2:
        assert price < 2*k*n
        assert price+point > 2*k*n+3*n*n
        assert price+stream < 2*k*n+n+2*n*n
    if k == 3 and q in (1, 3):
        bills = price, price+point, price+stream
        assert bills == ((41, 338, 158) if q == 1 else (54, 297, 225))
    return price, volume


def corner(n):
    for i, t in sites(n):
        x, y = Fraction(1, 2**i), Fraction(1, 2**t)
        d = min(i, t)
        assert x/y == Fraction(2**(t-d), 2**(i-d))
        assert (max(i-t, 0), max(t-i, 0)) == (i-d, t-d)
        if i and t:
            assert (2*x-x)/x == (2*y-y)/y == 1
    if n > 1:
        assert (0-1) % n != (0-0) % n
        assert (n-1-0) % n == (0-1) % n and 2**(n-1) != Fraction(1, 2)


if __name__ == "__main__":
    exhaustive(1, [2, 2])
    exhaustive(4, [16, 19, 18, 18, 17, 18, 16, 16, 15, 16, 15, 14, 14, 14, 13, 12, 11])
    checked = 0
    for k in range(1, 9):
        n = k*k
        corner(n)
        slabs = [execute(k, q) for q in range(k+1)]
        for cap in range(n*n+1):
            price, volume = slabs[k-cap//(k*n)]
            assert volume <= cap and k*price <= 2*(n*n-cap) + 5*k*n
            checked += 1
        print("k", k, "slabs (price, volume)", slabs)
    print(checked, "caps passed")
