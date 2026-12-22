# Independent check of the three-colour runner

[Issue #375](https://github.com/barriecooper/computational-representation-theory/issues/375) · [Worked comparison](../mathematics/incidence/feedback.md#can-several-roots-share-one-implementation) · [Lean transfer](../../lean/CRT/Representations/Feedback/ColourRunner.lean)

Test the [audit prediction](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7942515825) by enumerating **all** subsets of the concrete state table. Keep even unused terminal copies in the candidate universe. Each pair records the visible observation first. Only roots have a legal step, with fixed unit charge and the indicated successor. All states are eligible. The first search tests coverage and closure without imposing any restriction on how many representatives a root can have. The second search independently compares every subset of the palette with every row.

Save the block as `check.py` and run `python3 check.py` with assertions enabled. Only the Python standard library is needed.

```python
from collections import Counter
from itertools import combinations, product


def subsets(items):
    for size in range(len(items) + 1):
        for choice in combinations(items, size):
            yield set(choice)


palette = range(3)
rows = [h for h in subsets(palette) if h]
counts = Counter()
tested = 0
for family in product(rows, repeat=3):
    roots = [(i, a) for i, row in enumerate(family) for a in row]
    stops = [(None, a) for a in palette]
    step = {(i, a): (None, a) for i, a in roots}
    states = roots + stops
    best = len(states) + 1
    for kept in subsets(states):
        tested += 1
        if {i for i, a in kept} != {0, 1, 2, None}:
            continue
        if all(x not in step or step[x] in kept for x in kept):
            best = min(best, len(kept))
    hit = min(len(h) for h in subsets(palette) if all(h & row for row in family))
    assert best == 3 + hit
    assert (best == 4) == bool(set.intersection(*family))
    counts[best] += 1
print(tested, sorted(counts.items()))
```

Expected output

```text
140608 [(4, 169), (5, 168), (6, 6)]
```

All 343 ordered triples agreed. The first number counts candidate subsets across the triples. The six size-six cases are permutations of three disjoint singleton rows. This finite experiment checks the encoding on small inputs. The Lean theorem covers arbitrary finite palettes and families and does not depend on this experiment.
