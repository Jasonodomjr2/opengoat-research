"""Check the last step of Case A using only sets and Cartesian products."""
from collections import Counter
from itertools import combinations, product
import sys


def check(data):
    # Index each low and V point by its group and position in the group.
    groups = [[(g, j) for j in range(5 if g < 4 else 6)] for g in range(7)]
    support = {x: set() for group in groups for x in group}
    if len(data) != 120:
        raise ValueError("expected 120 entries")
    values = iter(data)
    for r in range(20):
        for g, group in enumerate(groups):
            if g != r // 5:
                j = next(values)
                if not 0 <= j < len(group):
                    raise ValueError("point index outside its group")
                support[group[j]].add(r)

    counts = []
    for x, sx in support.items():
        if x[0] < 4 or len(sx) != 4:
            continue
        # The tagged line through x uses five more groups. Each has just
        # two points that have not occurred together with x in a plain row.
        choices = [[support[y] for y in group if sx.isdisjoint(support[y])]
                   for group in groups if x not in group]
        if any(len(c) != 2 for c in choices):
            raise ValueError("unexpected partner count")
        n = 0
        for five in combinations(choices, 5):
            for five_supports in product(*five):
                if all(a.isdisjoint(b) for a, b in combinations(five_supports, 2)):
                    n += 1
        counts.append(n)
    if len(counts) != 6:
        raise ValueError("expected six V points of plain degree four")
    return tuple(sorted(counts))


results = Counter(check(list(map(int, line.split()))) for line in sys.stdin if line.strip())
if not results:
    raise ValueError("empty input")
print("arrangements", sum(results.values()))
for pattern, frequency in sorted(results.items()):
    print(pattern, frequency)
histogram = Counter()
for pattern, frequency in results.items():
    for n in pattern:
        histogram[n] += frequency
print("degree-four points by number of choices", dict(sorted(histogram.items())))
if max(histogram) > 1:
    raise SystemExit("not all degree-four points have fewer than two choices")
print("Every degree-four V point has fewer than two choices.")
