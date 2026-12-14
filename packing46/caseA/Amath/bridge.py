"""Independent obstruction using a core and its transpose.
Input per line on standard input: core code, optional four-clique count,
then one-column count, pair count, triple count. Requires Python 3.10+.
"""
import sys
from itertools import combinations, product
from collections import Counter

def incidence(code):
    # A maps rows to their low-point supports, B maps low points to their rows.
    p = {}
    assert len(code) == 25
    for k, cell in enumerate([(1,3),(2,1),(3,2),(2,0),(3,0)]):
        f = tuple(map(int, code[5*k:5*k+5]))
        assert sorted(f) == list(range(5))
        p[cell] = f
    A = [0]*20
    B = [0]*20
    for r in range(20):
        for j in range(4):
            if j != r//5:
                x = 5*j + p.get((r//5,j),range(5))[r%5]
                A[r] |= 1<<x
                B[x] |= 1<<r
    return A,B

def classes(rows, skip):
    # A class chooses one member in every group except skip (4 skips none).
    result = []
    for C in product(*(range(5*i,5*i+5) for i in range(4) if i!=skip)):
        if all(not rows[i]&rows[j] for i,j in combinations(C,2)):
            mask = sum(1<<i for i in C)
            edges = sum(1<<(20*i+j) for i,j in combinations(C,2))
            result.append((mask,edges))
    return result

def columns(rows):
    # Two unordered four-sets, then one triple missing each group.
    # The last triple is forced by the unused members.
    full = classes(rows,4)
    partial = [classes(rows,i) for i in range(4)]
    last = dict(partial.pop())
    universe = (1<<20)-1
    for (a,x),(b,y) in combinations(full,2):
        if a & b:
            continue
        left = universe ^ a ^ b
        for c,z in partial[0]:
            if c & left != c:
                continue
            left1 = left ^ c
            for d,t in partial[1]:
                if d & left1 != d:
                    continue
                left2 = left1 ^ d
                for e,u in partial[2]:
                    if e & left2 != e:
                        continue
                    f = left2 ^ e
                    if f in last:
                        yield (a,b,c,d,e,f), x|y|z|t|u|last[f]

def triples(rows):
    # For each new column, enumerate adjacent pairs among its earlier
    # neighbors in the graph of columns with disjoint pair masks.
    cols = []
    prior = []
    pairs = 0
    out = []
    for col,edges in columns(rows):
        matches = {i for i,(_,e) in enumerate(cols) if not e & edges}
        for i in matches:
            for j in matches & prior[i]:
                out.append(col + cols[i][0] + cols[j][0])
        pairs += len(matches)
        prior.append(matches)
        cols.append((col,edges))
    return (len(cols),pairs,len(out)),out

def minimum_choices(A, U, W):
    # S is a V point's three plain rows. A tagged line with low points T
    # cannot contain this point if one of its low points is on any row in S.
    counts = []
    for S in U:
        if S.bit_count() == 3:
            forbidden = 0
            for r in range(20):
                if S >> r & 1:
                    forbidden |= A[r]
            assert forbidden.bit_count() == 9
            counts.append(sum((forbidden & T) == 0 for T in W))
    assert len(counts) == 12
    return min(counts)

def main():
    histogram = Counter()
    seen = set()
    n = m = u = v = 0
    for line in sys.stdin:
        code, *fields = line.split()
        assert len(fields) in (3,4) and code not in seen
        seen.add(code)
        expected = tuple(map(int,fields[-3:]))
        if expected[-1] == 0:
            continue
        n += 1
        A,B = incidence(code)
        actual, primal = triples(A)
        assert actual == expected
        u += len(primal)
        _, dual = triples(B)
        if dual:
            m += 1
            v += len(primal)
        for U in primal:
            for W in dual:
                histogram[minimum_choices(A,U,W)] += 1
    print('Input cores:', len(seen))
    print('Cores with triples:', n)
    print('Recomputed triples:', u)
    print('Cores with triples on both sides:', m)
    print('Primal triples on those cores:', v)
    print('Pairs of primal and dual triples:', sum(histogram.values()))
    print('Fewest choices for a point of plain degree three:', sorted(histogram.items()))
    assert (len(seen),n,u,m,v) == (21601,63,81,10,26)
    assert histogram == {0:72, 1:65, 2:43}
    print('Pairs passing the necessary test:', sum(t for k,t in histogram.items() if k>=3))

if __name__=='__main__':
    main()
