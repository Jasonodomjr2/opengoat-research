"""Eliminate a triangle at every vertex on both sides. Standard library only."""
from collections import Counter
from itertools import combinations
from math import isqrt

def cores(n):
    # Simple edges or isolated triple edges, including disconnected graphs.
    left=[3]*n
    edges=[]
    def extend(i):
        if i==n:
            yield tuple(edges)
            return
        rest=[j for j in range(i+1,n) if left[j]]
        degree=left[i]
        for nb in combinations(rest,degree):
            for j in nb:
                left[j]-=1
                edges.append((i,j))
            yield from extend(i+1)
            for j in nb:
                left[j]+=1
                edges.pop()
        if degree==3:
            for j in rest:
                if left[j]!=3:continue
                left[j]=0
                edges.extend([(i,j)]*3)
                yield from extend(i+1)
                del edges[-3:]
                left[j]=3
    yield from extend(0)

def determinant(n,edges):
    if n==0:return 1
    a=[[27*int(i==j) for j in range(n)] for i in range(n)]
    for i,j in edges:
        a[i][j]-=1
        a[j][i]-=1
    # Exact elimination by leading minors. All are positive.
    prev=1
    for i in range(n-1):
        pivot=a[i][i]
        assert pivot>0
        for j in range(i+1,n):
            for k in range(i+1,n):
                num=pivot*a[j][k]-a[j][i]*a[i][k]
                q,r=divmod(num,prev)
                assert r==0
                a[j][k]=q
        prev=pivot
    return a[-1][-1]

def cases(size):
    products=Counter()
    for k in range(size//4+1):
        n,r=divmod(size-4*k,3)
        if r:continue
        assert n%2==0 and n<=8
        ds=Counter(determinant(n,h) for h in cores(n))
        for d,m in ds.items(): products[(3*7**3)**k*48**(n//2)*d]+=m
        print(size,'vertices',k,'K4s',n,'triangles outside K4s',sum(ds.values()),'graphs',len(ds),'determinants')
    return products
if __name__=='__main__':
    assert __debug__
    l,r=cases(28),cases(18)
    print('Pairs of determinants tested',len(l)*len(r))
    hits=[(a,b) for a in l for b in r if isqrt(3*a*b)**2==3*a*b]
    print('Square tests passed',len(hits))
    assert l and r and not hits
