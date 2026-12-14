"""Run with Python 3.9+ from any directory. No third-party packages."""
from collections import Counter
from csv import reader
from itertools import combinations
from pathlib import Path

from triangle import squares, stats

def require(test, reason):
    if not test:
        raise ValueError(reason)

with Path(__file__).with_name("blocks30.csv").open(newline="") as f:
    blocks = [set(map(int, row)) for row in reader(f)]
require(len(blocks) == 30, "expected 30 blocks")
require(all(len(b) == 7 and b <= set(range(1,43)) for b in blocks),
        "each block must be a seven-subset of 1..42")
hits = Counter(len(a & b) for a,b in combinations(blocks,2))
require(hits == {0:14,1:421}, "invalid or changed lower-bound witness")
print("Boisclair witness: 30 blocks, 421 single intersections, 14 disjoint pairs.")
print("Minimum Hamming distance:", min(len(a^b) for a,b in combinations(blocks,2)))
counts = Counter(stats(L) for L in squares())
require(counts == {(75,5):6, (79,5):50}, "unexpected triangle result")
for (possible, maximum), freq in sorted(counts.items()):
    print(f"{freq} reduced squares with {possible} candidates, maximum {maximum} extra lines.")
print("PASS. The witness and the finite triangle lemma agree with the draft.")
