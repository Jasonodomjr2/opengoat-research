"""Compare raw per-core counts and the two lists of unlabelled V partitions."""
from collections import Counter
from pathlib import Path
from sys import argv
from Vcheck.verify import check
assert __debug__
a,b = [Path(p).read_text().splitlines() for p in argv[1:3]]
assert len(a)==len(b)==21601
assert all(x.split()[:1]+x.split()[-3:]==y.split() for x,y in zip(a,b))
print('All 21,601 per-core counts agree.')
counts=Counter({t.split()[0]:int(t.split()[-1]) for t in a if int(t.split()[-1])})
assert len(counts)==63 and sum(counts.values())==81
def read(file):
    rows=[check(x,canonical_counts=True) for x in Path(file).read_text().splitlines()]
    assert len(rows)==len(dict(rows))==81
    assert Counter(q for (q,v),n in rows)==counts
    assert max(sum(n) for k,n in rows)==12
    assert max(n[0] for k,n in rows)==1
    return dict(rows)
xs,ys=map(read,argv[3:5])
assert xs==ys
print('Both methods give the same 81 arrays on 63 cores after relabeling V points and columns.')
print('Counts of ordinary six-sets, grouped by number available:',sorted(Counter(map(sum,xs.values())).items()))
print('Counts omitting group H0:',sorted(Counter(n[0] for n in xs.values()).items()))
print('No array meets either required minimum of 18 overall and 3 omitting group H0.')
