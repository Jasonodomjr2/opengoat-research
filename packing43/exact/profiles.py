"""Shifted second moment check on 23 and 24 rows. Uses integers only."""
from itertools import combinations_with_replacement as multisets
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def minimum(column, L):
    values=[8 if s==5 else 0 for s in column]
    if sum(values)>L:
        return None
    for _ in range(L-sum(values)):
        i=min((i for i,s in enumerate(column) if s),
              key=lambda i:values[i]-2*(4-column[i]))
        values[i]+=1
    return sum((t-2*(4-s))**2 for s,t in zip(column,values))

def check(n):
    shapes=[a for a in multisets(range(6),6) if sum(a)==n]
    count=0
    viable=Counter()
    for columns in multisets(shapes,7):
        count+=1
        L=n*(n-1)-sum(s*(s-1) for a in columns for s in a)
        if not 0<=L<=2*(n-9):
            continue
        vals=[minimum(c,L) for c in columns]
        if None in vals:
            continue
        upper=L*L+(4*(n-22)-3)*L+4*(n*n-50*n+672)
        if sum(vals)<=upper:
            k=sum(a.count(5) for a in columns)
            viable[L//2,k]+=1
            assert n==23 and L in (26,28) and k in (4,5)
    print(n,'rows,',len(shapes),'shapes,',count,'multisets')
    for (e,k),num in sorted(viable.items()):
        print('  edges',e,'fives',k,'profiles',num)
    print('  total remaining',sum(viable.values()))
    assert sum(viable.values())=={23:9,24:0}[n]

if __name__=='__main__':
    check(23)
    check(24)
