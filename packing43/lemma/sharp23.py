"""Directly verify a sharp example for the 23-row leave bound."""
from collections import Counter
from itertools import combinations
from pathlib import Path

rows=Path(__file__).with_suffix('.txt').read_text().splitlines()
if len(rows)!=23 or any(len(x)!=7 or set(x)-set('012345') for x in rows):
    raise ValueError('Invalid dimensions or alphabet')
agreements=Counter(sum(a==b for a,b in zip(x,y)) for x,y in combinations(rows,2))
if agreements!={0:12,1:241}:
    raise ValueError(agreements)
print('PASS. Of 253 pairs, 241 agree once and 12 agree nowhere.')
for c in range(7):
    print('Column', c+1, 'class sizes', [sum(x[c]==str(i) for x in rows) for i in range(6)])
