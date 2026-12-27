"""Verify a quick or full observer CSV. Print medians and median absolute deviations."""
import csv
import sys
from collections import defaultdict
from functools import lru_cache
from itertools import product
from statistics import median

@lru_cache(None)
def oracle(tag, r, d):
    """Decode target order. Full Cartesian search on small examples only."""
    stop = tag in ("last", "second")
    if stop and d**(r-1) > 4096:
        # Independent colour costs. Forced zero at the terminal and last root.
        return {0: 0, 1: 2*(d-1), 2: 0}
    best = {}
    domains = [range(d) for _ in range(r)]
    if stop:
        domains[-1] = [0]
    if tag == "reject":
        domains[:2] = [[0], [1]]
    for bits in product(*domains):
        if stop:
            values = (0,) + bits
        else:
            writes = [(i, bits[i]) for i in range(r)]
            writes += [(r+j, bits[i]) for i in range(r) for j in range(r)]
            writes += [(2*r+j, bits[i]) for j in range(r-1) for i in (j, j+1)]
            table = dict(writes)
            if any(table[t] != b for t, b in writes):
                continue
            values = tuple(table[t] for t in range(3*r-1))
        for j, cost in enumerate((sum(values), sum(d-1-b for b in values), 0)):
            best[j] = min(cost, best.get(j, cost))
    return best

def check(x):
    tag, r, d = x['family'], x['r'], x['D']
    stop = tag in ('last', 'second')
    best = oracle(tag, r, d)
    codes = [x[k] for k in ('up', 'down', 'tie')]
    for j, v in enumerate(codes):
        if not best:
            assert v == 1
            continue
        assert v > 1
        values = []
        for _ in range(r+1 if stop else 3*r-1):
            v, colour = divmod(v, d+1)
            assert colour < d  # projection failures encoded as d
            values.append(colour)
        if stop:
            assert values[0] == values[-1] == 0
        else:
            assert len(set(values)) == 1
        cost = (sum(values), sum(d-1-b for b in values), 0)[j]
        assert cost == v-1 == best[j]
    if best:
        assert codes[0] != codes[1]
    for count, total in [('w','warm_sum'), ('q','batch_sum')]:
        assert x[total] == sum(codes[j % 3]+x['scans'] for j in range(x[count]))
    comparisons = sum(i*(r-i)-1 for i in range(1,r))
    assert x['entries'] == r*r and x['comparisons'] == comparisons
    assert x['cut'] == 2*r*r*comparisons and x['tally'] == (r-1)*r*r
    assert x['ear'] == 2*r-1
    assert x['scans'] <= x['budget']
    if stop:
        cheap = r-1 if x['route'] == 'C' else 1 + (tag == 'second')
        assert x['scans'] == x['budget'] == cheap*d+(r-1-cheap)*d*d
    elif best:
        assert x['budget'] == x['scans'] == 4*(r-1)

def stats(values):
    m = median(values)
    return f"{m:.2f}±{median(abs(v-m) for v in values):.2f}"

def report(path):
    groups = defaultdict(list)
    with open(path, newline='') as f:
        for row in csv.DictReader(f):
            x = {k: v if k in ('family','route') else int(v) for k,v in row.items()}
            check(x)
            groups[(x['family'],x['r'],x['D'],x['route'])].append(x)
    full = any(x['q'] == 1024 for xs in groups.values() for x in xs)
    assert len(groups) == (52 if full else 10)
    print("family r D route scans/budget | plan setup warm/query | cold batches in µs (median±MAD)")
    for (tag,r,d,route),xs in groups.items():
        qs = sorted({x['q'] for x in xs})
        assert qs == ([1,4] if route == 'A' or not full else [1,4,32,256,1024])
        reps = range(6 if full else 2)
        assert sorted((x['rep'],x['q']) for x in xs) == list(product(reps,qs))
        first = [x for x in xs if x['q']==1]
        z = xs[0]
        assert all(x[k]==z[k] for k in ('up','down','tie','budget','scans') for x in xs)
        if route=='A':
            assert all(x[k]==groups[tag,r,d,'B'][0][k] for k in ('up','down','tie','scans') for x in xs)
        print(tag,r,d,route,f"{z['scans']}/{z['budget']}",
              *(stats([x[k]/1000 for x in first]) for k in ('plan_ns','setup_ns')),
              stats([x['warm_ns']/x['w']/1000 for x in first]),
              *(stats([x['batch_ns']/1000 for x in xs if x['q']==q]) for q in qs))


    if not full:
        return
    print("C faster cold medians, predicted wins, correct signs, wins if C plan free")
    for q in (1,4,32,256,1024):
        signs = []
        for (tag,r,d,route),xs in groups.items():
            if route != 'B' or tag != 'last':
                continue
            b = [x for x in xs if x['q']==q]
            c = [x for x in groups[tag,r,d,'C'] if x['q']==q]
            left = median(x['batch_ns'] for x in b)
            right = median(x['batch_ns'] for x in c)
            predicted = q*(r-2)*d*(d-1) > c[0]['cut']+c[0]['tally']
            free = max(0,right-median(x['plan_ns'] for x in c))
            signs.append((right<left, predicted, (right<left)==predicted, free<left))
        print(q, *(sum(v) for v in zip(*signs)))
    # Compare stratified medians to reveal order sensitivity.
    for tag,r,d in [('last',5,4),('last',8,8),('path',5,2),('reject',5,2)]:
        for route in 'BC':
            xs = [x for x in groups[tag,r,d,route] if x['q']==1]
            print(tag,r,d,route,"one-shot medians by repetition parity (µs)",
                  *(round(median(x['batch_ns'] for x in xs if x['rep']%2==p)/1000,2)
                    for p in (0,1)))
if __name__ == '__main__':
    report(sys.argv[1])
