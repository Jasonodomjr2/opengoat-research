"""Exhaustive order-six grid check for the two-saturated-point case.

Python 3, standard library only. A 1 bit means a permutation is present.
No bound on permutation codes and no external data are assumed.
"""

from collections import Counter
from itertools import permutations


P = list(permutations(range(6)))
def mask(indices):
    return sum(1 << i for i in indices)


def indices(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


starts = [mask(i for i, p in enumerate(P) if p[0] == a) for a in range(6)]
disjoint, compatible = [], []
for p in P:
    agreements = [sum(a == b for a, b in zip(p, t)) for t in P]
    disjoint.append(mask(j for j, a in enumerate(agreements) if a == 0))
    compatible.append(mask(j for j, a in enumerate(agreements) if a <= 1))


def color_count(remaining):
    """Partition into classes of pairwise incompatible permutations."""
    count = 0
    while remaining:
        count += 1
        available = remaining
        while available:
            b = available & -available  # first permutation lexicographically
            remaining ^= b
            available ^= b
            available &= ~compatible[b.bit_length() - 1]
    return count


histogram = Counter()
def rectangles(k, next_rows, extras):
    if k == 5:
        histogram[color_count(extras)] += 1
        return
    for j in indices(next_rows & starts[k]):
        rectangles(k + 1, next_rows & disjoint[j], extras & compatible[j])


# Fix the first permutation to 012345. Each subsequent row k starts with k.
rectangles(1, disjoint[0], compatible[0])
print("rectangles:", sum(histogram.values()))
print("color count -> frequency:", sorted(histogram.items()))
if sum(histogram.values()) != 9408 or max(histogram) > 18:
    raise SystemExit("unexpected rectangle count or an unresolved case")
print("PASS. No five disjoint rows have 19 pairwise compatible extensions.")
