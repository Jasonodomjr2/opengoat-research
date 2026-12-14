"""Check plain-row witnesses directly and count possible six-sets on tagged lines."""
from collections import Counter
from itertools import combinations
from sys import argv

def check(word, canonical_counts=False):
    v = list(map(int, word.split()))
    assert len(v) == 120
    groups = [[(g,i) for i in range(5 if g<4 else 6)] for g in range(7)]
    rows = []
    seen = set()
    support = {p:set() for G in groups for p in G}
    for r in range(20):
        g = r//5
        row = v[6*r:6*r+6]
        row.insert(g, 5) # heavy point has index 5
        for h,x in enumerate(row):
            if h != g:
                support[h,x].add(r)
        for a,b in combinations(enumerate(row),2):
            assert (a,b) not in seen
            seen.add((a,b))
        rows.append(row)
    for g in range(4):
        for h in range(7):
            if g != h:
                assert len(set(row[h] for row in rows[5*g:5*g+5])) == 5
    for h,G in enumerate(groups):
        assert sorted(len(support[p]) for p in G) == ([3]*5 if h<4 else [3]*4+[4]*2)
    def count(rem,used):
        if not rem:
            return 1
        return sum(count(rem[1:],used|support[p]) for p in rem[0] if used.isdisjoint(support[p]))
    block_counts = [count(groups[:g]+groups[g+1:], set()) for g in range(7)]
    tree = ((0,1),(0,2),(0,3),(1,2),(2,3),(3,1),(1,0))
    for g,h in tree:
        assert [row[h] for row in rows[5*g:5*g+5]] == list(range(5))
    code = ''.join(str(row[h]) for g,h in ((1,3),(2,1),(3,2),(2,0),(3,0))
                   for row in rows[5*g:5*g+5])
    # Canonical under renaming V columns and permuting each symbol set.
    raw = [tuple(sorted(tuple(sorted(support[p])) for p in group)) for group in groups[4:]]
    order = sorted(range(3),key=raw.__getitem__)
    columns = tuple(raw[i] for i in order)
    if canonical_counts:
        block_counts = block_counts[:4]+[block_counts[4+i] for i in order]
    assert len(set(columns))==3
    return (code,columns),block_counts
if __name__=='__main__':
    path = argv[1] if len(argv)>1 else 'witnesses.txt'
    samples = [check(line) for line in open(path)]
    scan = [a for key,a in samples]
    keys = [key for key,a in samples]
    assert len(keys)==len(set(keys))==81
    if len(argv)>2:
        expected = Counter({q[0]:int(q[3]) for q in (line.split() for line in open(argv[2])) if int(q[3])})
        assert Counter(k for k,c in keys)==expected
    assert all(sum(a)<18 for a in scan)
    print('Number of distinct plain witnesses',len(keys))
    print('Rows checked',20*len(scan))
    print('Distribution of possible six-sets among witnesses',sorted(Counter(map(sum,scan)).items()))
    print('Largest count for each omitted group',[max(a) for a in zip(*scan)])
    print('Largest combined count omitting an H group',max(sum(a[:4]) for a in scan))
    print('Largest combined count omitting a V group',max(sum(a[4:]) for a in scan))
