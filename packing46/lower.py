"""Check the given 45-line construction directly, outside Lean."""
from pathlib import Path
from itertools import combinations
import re
lines=[]
for line in Path("bfinal/lean/Base46.lean").read_text().splitlines():
    m=re.fullmatch(r"  \| (\d+) => \{([0-9,]+)\}",line)
    if m:
        assert int(m[1])==len(lines)
        row=tuple(map(int,m[2].split(',')))
        assert len(row)==len(set(row))==7 and min(row)>=0 and max(row)<46
        lines.append(row)
assert __debug__ and len(lines)==45
pairs=[p for row in lines for p in combinations(sorted(row),2)]
assert len(pairs)==len(set(pairs))==945
print('45 lines use 945 distinct pairs. Point 45 unused:',all(45 not in r for r in lines))
