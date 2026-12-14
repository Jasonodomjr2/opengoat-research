"""Check the plain arrays and enumerate the singleton lines through each anchor."""
import sys
from itertools import combinations,product
from collections import Counter

def verify(s):
    types, data=s.split()
    assert len(types)==42 and len(data)==147
    assert Counter(types)==Counter('0'*5+'1'*5+'2'*5+'3'*27)
    G=[list(range(i*6,i*6+6)) for i in range(7)]
    for g in G:
        for i in '012': assert sum(types[x]==i for x in g)<=1
    rows=[{6*g+int(data[7*r+g]) for g in range(7)} for r in range(21)]
    assert all(x in '012345' for x in data)
    assert all(len(r&t)<=1 for r,t in combinations(rows,2))
    A=[[x for x in range(42) if types[x]==i] for i in '012']
    hist=[{r for r,R in enumerate(rows) if x in R} for x in range(42)]
    for a in A:
        assert all(len(set(a)&r)<=1 for r in rows)
        assert sum(not(set(a)&r) for r in rows)<=1
        assert all(4<=len(hist[x])<=5 for x in a)
    assert all(3<=len(h)<=6 for h in hist)
    candidates=[]
    for a in A:
        for x in a:
            if len(hist[x])==5:continue
            choices=[[y for y in g if types[y]=='3' and not(hist[x]&hist[y])] for g in G if x not in g]
            assert len(choices)==6
            q=0
            for five in combinations(choices,5):
                for S in product(*five):
                    if all(not(hist[u]&hist[v]) for u,v in combinations(S,2)):
                        q+=1
            candidates.append(q)
    return [sum(not(set(a)&r) for r in rows) for a in A], candidates

arr=[s for s in open(sys.argv[1]) if s.strip()]
assert len(arr)==len(set(arr))==6
for i,s in enumerate(arr,1):
    d,opts=verify(s)
    print(i, 'omissions',d,'singleton options per required anchor',opts)
    assert 0 in opts
