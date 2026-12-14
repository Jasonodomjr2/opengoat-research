"""Independent necessary-condition check for maximal cliques on pages 10-12.
Represent each outside point appearing in W_i by the set of i it misses.
Represent its occurrences in external blocks by a subset of their indices.
"""
from itertools import combinations, combinations_with_replacement
from math import comb
from collections import Counter
from functools import lru_cache
def points(k):
    # Types are (deficit, membership pattern, number of external occurrences).
    # Accumulate possible points by membership, using an exact cover
    # of the number of available places in each set. This permits repeats.
    def go(used,remaining,h,exceptions,minimum):
        if max(remaining)==0:
            yield used,h
            return
        i=next(t for t in range(k) if remaining[t])
        for m in range(1,1<<k):
            if not (m>>i&1):continue
            n=m.bit_count()
            have=[t for t in range(k) if m>>t&1]
            if any(not remaining[t] for t in have):continue
            for f in range(int(n>1),3):
                if (m,f)<minimum:continue
                if f==2 and exceptions==2:continue
                e=6-f-k+n
                if e<0 or e>33-6*k:continue
                if not all(h[t]+f<=4 for t in have):continue
                nr,nh=remaining[:],h[:]
                for t in have:
                    nr[t]-=1
                    nh[t]+=f
                least=(m,f) if nr[i] else (0,0)
                yield from go(used+[(f,m,e)],nr,nh,exceptions+(f==2),least)
    yield from go([],[7-k]*k,[0]*k,0,(0,0))

@lru_cache(None)
def slots(r,e):
    return [sum(1<<x for x in c) for c in combinations(range(r),e)]

def arrange(k,p):
    r=33-6*k
    full=(1<<r)-1
    # Each point may occur in any e distinct external blocks.
    p=sorted(p,key=lambda q:(-q[2],-q[1].bit_count()))
    remain=[[sum(e for f,m,e in p[t:] if m>>i&1) for i in range(k)]
            for t in range(len(p)+1)]
    def go(t,cover,chosen):
        if any((full^cover[i]).bit_count()>remain[t][i] for i in range(k)):return False
        if t==len(p):return True
        f,m,e=p[t]
        # Relabel the blocks so the first subset occupies the first e slots.
        opts=slots(r,e) if t else [(1<<e)-1]
        # Refine interchangeable slot classes by previously chosen subsets.
        classes=[full]
        for v in chosen:
            classes=[j for c in classes for j in (c&v,c&~v) if j]
        for s in opts:
            if any(s&c and (c&~s) and (s&c).bit_length() > ((c&~s)&-(c&~s)).bit_length() for c in classes):continue
            if any((s&v).bit_count()>1 for v in chosen):continue
            if go(t+1,[cover[i]|s if m>>i&1 else cover[i] for i in range(k)],chosen+[s]):
                return True
        return False
    return go(0,[0]*k,[])

def check(k):
    count=Counter()
    outcomes=Counter()
    for p,h in points(k):
        count['patterns']+=1
        if any(sum(1 for f,m,e in p if m>>i&1 and m>>j&1)>5-k
               for i,j in combinations(range(k),2) if min(h[i],h[j])>=3):continue
        count['after cross inequality']+=1
        if any(sum(e for f,m,e in p if m>>i&1)<33-6*k for i in range(k)): continue
        count['after degree test']+=1
        if not arrange(k,p):continue
        count['with external slot assignments']+=1
        if k==4:
            assert len(p)==12 and all(f==0 and e==3 for f,m,e in p)
        if k==5:
            assert all(f!=2 for f,m,e in p)
        outcomes[(len(p),sum(f==0 for f,m,e in p),sum(f==2 for f,m,e in p))]+=1
    assert count['patterns']=={4:121944,5:168065}[k]
    expected={(12,12,0):1} if k==4 else {(8,1,0):15,(7,0,0):30}
    assert outcomes==expected
    print(k,dict(count),dict(sorted(outcomes.items())),flush=True)


# Test the graphs on the six missed points after excluding four-cliques.
pairs = list(combinations(range(6), 2))
position = {p: i for i, p in enumerate(pairs)}
def edge(i, j):
    return 1 << position[min(i, j), max(i, j)]

def test_graphs(a):
    outcomes = set()
    counts = [0, 0]
    for graph in range(1 << 15):
        def adj(i, j):
            return i != j and bool(graph & edge(i, j))
        if any(sum(adj(i, j) for j in range(a)) > 1 for i in range(a)):
            continue
        if any(not adj(i, j) and any(adj(i, k) and adj(j, k) for k in range(6))
               for i, j in combinations(range(a), 2)):
            continue
        counts[0] += 1
        maximal = max(len(S) for n in range(1, 7)
                      for S in combinations(range(6), n)
                      if all(not adj(i, j) for i, j in combinations(S, 2)))
        if a == 6:
            maximal = min(maximal, 3)  # j ≤ 2 by block regular counts
        for u in range(min(a-2, 2, 6-a) + 1):
            h = 6 - a + u
            for rep in combinations_with_replacement(range(1, maximal), 9-h):
                # 1 stands for j=1, other entries represent j≥2.
                # A list of length 9−h is padded by extra ones. The
                # test below limits the sum over the entries j≥2.
                if sum(j for j in rep if j > 1) > 9-h:continue
                if a == 6 and rep.count(2) > 2:continue
                delta = sum(j-1 for j in rep)
                if h+delta > 4:continue
                p = sum(comb(j, 2) for j in rep)
                if graph.bit_count() != 6+h-p:continue
                N = 18 + h + delta
                reg_edges = sum(adj(i, j) for i, j in combinations(range(a), 2))
                assert N >= 21 and (N == 22 or (a, h, reg_edges) == (3, 3, 1))
                outcomes.add((N, a, h))
                counts[1] += 1
    print('regular neighbors', a, 'graphs after matching test', counts[0],
          'feasible counts', counts[1], 'possible (N, a, h)', sorted(outcomes))
    return outcomes


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    check(4)
    check(5)
    for a in range(2,7):
        test_graphs(a)
