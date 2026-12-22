"""Independent reachable-state replay of the locked one-miss monitor."""
from collections import defaultdict


def step(state, bit):
    phase, tag, count = state
    if phase == 'start':
        nxt = 'X' if bit else 'P'
    elif phase == 'P' or phase == str(bit):
        nxt = str(bit)
    else:
        nxt = 'X'
    for d in (0, 1) if tag is None else (tag,):
        misses = 0 if nxt == 'X' else count + (d != bit)
        if misses <= 1:
            yield nxt, d, misses


def reachable():
    todo = [('start', None, 0)]
    seen = set()
    while todo:
        s = todo.pop()
        if s not in seen:
            seen.add(s)
            for i in range(2):
                todo.extend(step(s, i))
    return seen


def solve(project):
    rows = defaultdict(set)
    live = set()
    for s in reachable():
        live.add(project(s))
        for i in range(2):
            rows[project(s), i].update(map(project, step(s, i)))
    counts = [len(live)]
    while True:
        nxt = {s for s in live if all(rows[s, i] & live for i in range(2))}
        counts.append(len(nxt))
        if live == nxt:
            return counts, live
        live = nxt


if __name__ == '__main__':
    for s in sorted(reachable()):
        print(s, *[list(step(s, i)) for i in range(2)])
    print(solve(lambda s: s))
    print(solve(lambda s: (s[0], s[2])))
