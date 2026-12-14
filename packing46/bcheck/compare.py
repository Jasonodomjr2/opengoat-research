"""Normalize rows as supplied, and compare actual partitions up to renaming."""
from pathlib import Path
import sys,itertools
def parse(line):
    t,s=line.split()
    assert len(t)==42 and len(s)==147
    g=[[] for _ in range(7)]
    for j in range(7):
        for a in range(6):
            supp=tuple(i for i in range(21) if int(s[7*i+j])==a)
            assert 3<=len(supp)<=6
            g[j].append((t[6*j+a],supp))
    for i,k in itertools.combinations(range(21),2):
        assert sum(s[7*i+j]==s[7*k+j] for j in range(7))<=1
    return tuple(sorted(tuple(sorted(col)) for col in g))
def read(src):
    a=[parse(line) for line in Path(src).read_text().splitlines()]
    assert len(a)==len(set(a))==6
    return sorted(a)
assert __debug__ and read(sys.argv[1])==read(sys.argv[2])
print('The two searches give the same six arrays up to relabeling.')
