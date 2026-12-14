"""Direct line-extension audit. Supply Case A triples.txt and Case B arrays.txt."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

V=set(range(46))
groups=[set(range(6*g,6*g+6))|{45} for g in range(7)]

def decode_a(s):
    a=list(map(int,s.split()))
    assert len(a)==120
    blocks=groups+[{5,11,17,23,42,43,44}]
    for r in range(20):
        row=a[6*r:6*r+6]
        row.insert(r//5,5)
        assert len(row)==7 and 0<=min(row) and max(row)<6
        blocks.append({6*i+x for i,x in enumerate(row)})
    return blocks

def decode_b(s):
    a,t=s.split()
    assert len(a)==42 and len(t)==147
    assert set(a)<=set("0123") and set(t)<=set("012345")
    blocks=groups+[{i for i,x in enumerate(a) if int(x)==j}|({42,43,44}-{42+j})
                   for j in range(3)]
    blocks+=[{6*i+int(x) for i,x in enumerate(t[7*r:7*r+7])} for r in range(21)]
    return blocks

def audit(blocks):
    assert all(len(x)==7 and x<=V for x in blocks)
    assert all(len(x&y)<=1 for x,y in combinations(blocks,2))
    d=Counter(i for l in blocks for i in l)
    assert max(d.values())<=7
    # A new line is an increasing sequence of seven mutually unused neighbors.
    # Every point on it still needs at least one line.
    rem={x:{y for y in V if x<y and d[y]<7} for x in V if d[x]<7}
    for block in blocks:
        for x in block & rem.keys():
            rem[x]-=block
    def go(candidates,chosen):
        if len(chosen)==7:
            yield chosen
        elif len(candidates)>=7-len(chosen):
            for x in candidates:
                yield from go(rem[x]&candidates,chosen+[x])
    lines=list(go(set(rem),[]))
    counts=Counter(x for line in lines for x in line)
    failed=[x for x in rem if counts[x]+d[x]<7]
    assert failed
    return len(lines),len(failed)

if __name__=='__main__':
    assert __debug__ and len(sys.argv)==3
    for kind,read,n,path in zip("AB",[decode_a,decode_b],[81,6],sys.argv[1:]):
        results=[audit(read(s)) for s in Path(path).read_text().splitlines()]
        assert len(results)==n
        print(kind, n, "rejected")
        print("Candidate lines and frequencies",sorted(Counter(x for x,y in results).items()))
        print("Fewest deficient points in any arrangement",min(y for x,y in results))
