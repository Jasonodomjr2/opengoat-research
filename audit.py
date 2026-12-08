"""Audit the dense reduction, the published example certificates and the exact table counts."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import json
from circuits import check, indices, rows_from_masks, solve_six, transpose

DENSE = tuple(v for v in range(64) if v.bit_count() in (4, 5))
TRIPLES = tuple(v for v in range(1, 64, 2) if v.bit_count() == 3)


def prepare():
    table = []
    for half in TRIPLES:
        subsets = [v for v in range(1,64) if v.bit_count() >= 2 and
                   (v & half == v or v & half == 0)]
        needed = {v: 1 << i for i, v in enumerate(subsets)}
        needs = [needed.get(m & half, 0) | needed.get(m & (63 ^ half), 0) for m in DENSE]
        cost = []
        for selected in range(256):
            picks = [subsets[i] for i in indices(selected)]
            count = 0
            for block in (half, 63 ^ half):
                pairs = sum(v.bit_count() == 2 and v & block == v for v in picks)
                count += pairs + (1 + (pairs == 0) if block in picks else 0)
            cost.append(count)
        table.append((needs, cost))
    return table


def audit_first(args):
    first, detailed = args
    table = prepare()
    hist = Counter()
    for rest in combinations(range(first + 1, len(DENSE)), 7):
        inds = (first,) + rest
        p,q,r,s,t,u,v,w = inds
        best = min(cost[ns[p] | ns[q] | ns[r] | ns[s] | ns[t] | ns[u] | ns[v] | ns[w]]
                   for ns, cost in table)
        hist[best] += 1
        if detailed or best == 8:
            rows = rows_from_masks([DENSE[i] for i in inds])
            solve_six(rows)  # builds a gate list and checks all 64 selected inputs
    return hist


@cache
def stirling(n, k):
    if n == 0:
        return int(k == 0)
    return 0 if k <= 0 or k > n else stirling(n-1,k-1) + k * stirling(n-1,k)


@cache
def distinct(r,c):
    simpler = sum(stirling(r,i) * stirling(c,j) * distinct(i,j)
                  for i in range(1,r+1) for j in range(1,c+1) if (i,j) != (r,c))
    return 2 ** (r*c) - simpler


def count(n, limit):
    return sum(stirling(n,r) * stirling(n,c) * distinct(r,c)
               for r in range(1,n+1) for c in range(1,n+1) if min(r,c) <= limit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--every-circuit', action='store_true', help='also construct and replay every dense-family circuit')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    totals = Counter()
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for result in pool.map(audit_first, [(i, args.every_circuit) for i in range(14)]):
            totals.update(result)
    assert sum(totals.values()) == comb(21,8) == 203490
    assert dict(totals) == {4:810, 5:26520, 6:127530, 7:48450, 8:180}
    print('Dense families by best two-triple dictionary cost:', sorted(totals.items()))
    print('Replayed dense-family circuits:', 203490 if args.every_circuit else totals[8])
    for name, item in json.loads(Path(__file__).with_name('examples.json').read_text()).items():
        print(name, check(item['rows'], item['certificate']), 'gates')
    for n in (2,3):
        allrows = range(1 << n)
        from itertools import product
        direct = Counter()
        for rows in product(allrows, repeat=n):
            cols = [tuple((r>>j)&1 for r in rows) for j in range(n)]
            direct[min(len(set(rows)),len(set(cols)))] += 1
        assert all(count(n,k)==sum(v for i,v in direct.items() if i<=k) for k in range(1,n+1))
    assert count(8,8) == 2**64
    print('At most five profiles:', count(8,5))
    print('At most six profiles:', count(8,6))
    print('Additional labeled tables:', count(8,6)-count(8,5))
    rng = Random(20261207)
    for i in range(3000):
        possible = [rng.randrange(256) for _ in range(rng.randrange(1,7))]
        rows = tuple(rng.choice(possible) for _ in range(8))
        solve_six(transpose(rows) if i%2 else rows)
    print('3000 additional seeded cases replayed on all 64 cells.')


if __name__ == '__main__':
    main()
