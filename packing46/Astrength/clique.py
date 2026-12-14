"""Reconstruct the 28 given lines and search for a five-clique cover."""
from itertools import combinations


def blocks(line):
    a=list(map(int,line.split()))
    assert len(a)==120 and all(0<=x<5+(i%6>=3) for i,x in enumerate(a))
    lines=[set(range(6*i,6*i+6))|{45} for i in range(7)]+[{5,11,17,23,42,43,44}]
    for r in range(20):
        vals=a[6*r:6*r+6]
        vals.insert(r//5,5)
        lines.append({6*i+t for i,t in enumerate(vals)})
    assert all(len(x&y)<=1 for x,y in combinations(lines,2))
    return lines


def cover(lines):
    """Re-run the search independently of the supplied choices."""
    adjacent=[set() for _ in range(46)]
    for line in lines:
        for x in line:
            adjacent[x].update(line-{x})

    def go(free,n,skip):
        if not free:
            return []
        if n==0:
            return [sorted(free)] if len(free)<=skip else None
        a=min(sorted(free),key=lambda x:len(adjacent[x]&free))
        possible=sorted(adjacent[a]&free)
        for size in range(len(possible),-1,-1):
            for t in combinations(possible,size):
                if all(y in adjacent[x] for x,y in combinations(t,2)):
                    rest=go(free-set(t)-{a},n-1,skip)
                    if rest is not None:
                        return [[a]+list(t)]+rest
        if skip:
            rest=go(free-{a},n,0)
            if rest is not None:
                return rest+[[a]]

    for skip in [0,1]:
        for a in range(24,42):
            u=[line for line in lines if a in line]
            if len(u)!=5:
                continue
            v=go(set(range(46)).difference(*u),5,skip)
            if v is not None:
                b=0
                if len(v)==6:
                    [b]=v.pop()
                return a,b,v+[[] for _ in range(5-len(v))]
    raise ValueError('no cover found')
