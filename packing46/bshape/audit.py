"""Orbit-size and coverage audit via colored incidence graphs and matchings."""
import collections as co
from itertools import combinations
from functools import lru_cache
from math import factorial
import sys
import pynauty as pn

def degrees(b):
    return (4,4,4,4,4,1) if b else (5,4,4,4,4,0)

def check_graphs(lines):
    ids=set()
    counts=co.Counter()
    orbit=co.Counter()
    for line in lines:
        v=list(map(int,line.strip()))
        assert len(v)==63 and min(v)>=0 and max(v)<=5
        # Part i has no omission or a single omission.
        typ=tuple(int(5 in v[i::3]) for i in range(3))
        assert tuple(sorted(typ))==typ
        for i in range(3):
            assert tuple(v[i::3].count(k) for k in range(6))==degrees(typ[i])
            assert len(set(zip(v[i::3],v[(i+1)%3::3])))==21
        # Vertices 0..2 are parts, 3..17 anchors, 18..38 plain rows.
        adj={i:list(range(3+5*i,8+5*i)) for i in range(3)}
        for j in range(21):
            adj[18+j]=[3+5*i+v[3*j+i] for i in range(3) if v[3*j+i]!=5]
        graph=pn.Graph(39,adjacency_dict=adj,
                 vertex_coloring=[set(range(3)),set(range(3,18)),set(range(18,39))])
        cert=pn.certificate(graph)
        assert cert not in ids
        ids.add(cert)
        _,size,exp,_,_=pn.autgrp(graph)
        assert exp==0 and size==int(size)
        t=sum(typ)
        acting=24**(3-t)*120**t*factorial(3-t)*factorial(t)
        assert acting%int(size)==0
        counts[t]+=1
        orbit[t]+=acting//int(size)
    return counts,orbit

def matrices(r,c):
    # Generate every labelled bipartite projection directly, by row neighborhoods.
    if not r:
        assert sum(c)==0
        yield ()
        return
    for s in combinations([i for i,q in enumerate(c) if q],r[0]):
        rem=tuple(q-(i in s) for i,q in enumerate(c))
        if max(rem)<len(r):
            for tail in matrices(r[1:],rem):
                yield (s,)+tail

def proj_orbits(a,b):
    groups=co.Counter()
    examples={}
    for mat in matrices(degrees(a),degrees(b)):
        adj={i:[6+j for j in mat[i]] for i in range(6)}
        g=pn.Graph(12,adjacency_dict=adj,vertex_coloring=[set(range(6)),set(range(6,12))])
        signature=pn.certificate(g)
        examples[signature]=mat
        groups[signature]+=1
    return [(examples[key],mult) for key,mult in groups.items()]

def colorings(mat,c):
    edges=[(i,j) for i,ns in enumerate(mat) for j in ns]
    assert len(edges)==21
    masks=co.defaultdict(list)
    for d in set(degrees(c)):
        for t in combinations(range(21),d):
            if all(len({edges[k][i] for k in t})==d for i in (0,1)):
                masks[d].append(sum(1<<k for k in t))
    # Count labelled colorings by assigning pairwise disjoint matchings.
    # Partial assignments with the same used edge set count together.
    order=[5,4,4,4,4] if not c else [4,4,4,4,4,1]
    @lru_cache(None)
    def rec(taken,i):
        if i==len(order)-1:
            return int(((1<<21)-1)^taken in masks[order[i]])
        return sum(rec(taken|m,i+1) for m in masks[order[i]] if not taken&m)
    return rec(0,0)

def main():
    assert __debug__
    classes,orbit=check_graphs(sys.stdin)
    for t in range(4):
        a,b,c=t>2,t>1,t>0
        rows=proj_orbits(a,b)
        groups=sorted((mult,colorings(mat,c)) for mat,mult in rows)
        print('Omissions',t,'projection frequencies and coloring counts',groups,flush=True)
        total=sum(n*v for n,v in groups)
        print('Classes',classes[t],'summed orbit sizes',orbit[t],'labelled universe',total,flush=True)
        assert total==orbit[t]
    print('All',sum(classes.values()),'classes distinct and collectively exhaustive.')

if __name__=='__main__':
    main()
