"""Independent F₂ replay for the transport guide. Run with Python 3."""

from itertools import product


def square():
    """Execute each traversal, update, read and comparison of two branches."""
    prices = dict(bottom=1, right=1, top=1, left=1, swap=2, read=3)
    winners = []
    for x, y in product(range(2), repeat=2):
        for steps in range(4):  # four swaps already exceed the exhibited price
            trace = [("prepare", 1)]
            answers = []
            for path in (["bottom", "right", "top", "left"], []):
                a, b = x, y
                for op in path + ["swap"] * steps + ["read"]:
                    trace.append((op, prices[op]))
                    if op == "right":
                        b ^= a
                    elif op == "swap":
                        a, b = b, a
                answers.append(a)
            trace.append(("compare", 1))
            if answers[0] != answers[1]:
                assert steps % 2 and x
                winners.append((sum(v for _, v in trace), steps, x, y, trace))
    best = min(winners)
    assert best[:4] == (16, 1, 1, 0)
    assert 1 + 4 + 2 * 4 * prices["swap"] > best[0]
    print("first", *best)
    # Replace two reads and comparison by a joint test priced at two.
    assert best[0] - 2 * prices["read"] - 1 + 2 == 11


def hidden_block():
    """Removing only the visible shear is cheaper than restoring every state."""
    states = list(product(range(2), repeat=4))
    original = [(x, y ^ x, u, v ^ u) for x, y, u, v in states]
    repaired = [(x, y, u, v ^ u) for x, y, u, v in states]
    assert len(set(repaired)) == len(states)
    assert all(g[:2] == z[:2] for g, z in zip(repaired, states))

    def image(target):
        return {tuple(x ^ y for x, y in zip(h, g)) for h, g in zip(original, target)}

    assert len(image(repaired)) == 2 and len(image(states)) == 4
    assert {h[1] ^ z[1] for h, z in zip(original, states)} == {0, 1}
    print("independent channels for three copies: visible 3, full 6")


def alternatives():
    """Two nearby parallel arrows can beat either tree comparison."""
    x = (1, 0)
    cheap = [(1, x), (1, (x[0], x[1] ^ x[0]))]
    tree = (10, x)
    assert cheap[0][1] != cheap[1][1]
    assert sum(price for price, _ in cheap) == 2 < tree[0] + cheap[1][0]
    print("route overhead before preparation: pair 2, fundamental 11")


if __name__ == "__main__":
    square()
    hidden_block()
    alternatives()
