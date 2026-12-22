"""Replay the two fixed instruction streams in the finite preview game."""
from itertools import product


def price(word, default):
    return 1 + len(word) + sum(1 if bit == default else 2 for bit in word)


def check(n, k):
    # Group complete words by information available at installation.
    worst = {}
    for word in product(range(2), repeat=n):
        pair = [price(word, bit) for bit in range(2)]
        costs = worst.setdefault(word[:k], [0, 0])
        for bit in range(2):
            costs[bit] = max(costs[bit], pair[bit] - min(pair))
    game = max(map(min, worst.values()))
    majority = max(pair[int(2 * sum(head) > k)] for head, pair in worst.items())
    predicted = max(0, n - 2 * ((k + 1) // 2))
    if game != predicted or majority != game:
        raise AssertionError((n, k, game, majority, predicted))
    return game


if __name__ == "__main__":
    for horizon in range(11):
        print(horizon, [check(horizon, k) for k in range(horizon + 1)])
