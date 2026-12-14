"""Deterministic lift of PG(3,2) and Stinson's two-point deletion.
Pure Python 3.10+. All 0-based point labels are local to the 43-point output.
"""
from itertools import combinations
from collections import Counter
from pathlib import Path
import csv
import sys

SHIFTS = ('0000000', '0001020', '2002010', '0002212', '0211210',
          '1001221', '0121020', '2011020', '0211001', '2012211',
          '0200011', '1022212', '0120112', '2021021', '0001212')

def check(family, points, count):
    if len(family) != count or not all(len(b)==7 and b <= points for b in family):
        raise ValueError("bad size or label")
    if any(len(b&c)>1 for b,c in combinations(family,2)):
        raise ValueError("pair collision")

def build():
    blocks=[]
    for i, shifts in enumerate(SHIFTS, 1):
        incident=[j for j in range(1,16) if (i&j).bit_count()%2==0]
        for s in range(3):
            blocks.append({3*(j-1)+(s+int(a))%3
                           for j,a in zip(incident,shifts,strict=True)})
    check(blocks,set(range(45)),45)
    if any(sum(x in b for b in blocks)!=7 for x in range(45)):
        raise ValueError("incorrect degree in the lift")
    x,y=sorted(blocks[0])[:2]
    labels={z:i for i,z in enumerate(sorted(set(range(45))-{x,y}))}
    kept=[{labels[z] for z in b} for b in blocks if not (b&{x,y})]
    check(kept,set(range(43)),32)
    return kept

def cliques(blocks):
    # Edges join uncovered pairs. A new block is exactly a 7-clique.
    U=set(range(43))
    graph=[U.difference({i},*(b for b in blocks if i in b)) for i in range(43)]
    def go(part, allowed):
        if len(part)==7:
            yield set(part)
            return
        while len(part)+len(allowed)>=7:
            v=min(allowed)
            allowed.remove(v)
            yield from go(part+[v], allowed & graph[v])
    yield from go([], U)

def main():
    model=build()
    path=Path(__file__).with_name('packing32.csv')
    if '--write' in sys.argv:
        with path.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(sorted(b) for b in model)
    with path.open() as f:
        raw=[set(map(int,line)) for line in csv.reader(f)]
    check(raw,set(range(43)),32)
    if raw!=model: raise ValueError("CSV differs from model")
    print("All 496 block pairs checked. Point degrees:",dict(sorted(Counter(
         sum(i in b for b in raw) for i in range(43)).items())))
    print("Direct additions:",len(list(cliques(raw))))
    # Any t+1 replacements would require at least t+1 candidate blocks.
    for t in [1,2,3]:
        hist=Counter()
        for removed in combinations(range(32),t):
            left=[b for i,b in enumerate(raw) if i not in removed]
            possible=list(cliques(left))
            hist[len(possible)]+=1
            if len(possible)>t:
                for chosen in combinations(possible,t+1):
                    if all(len(b&c)<=1 for b,c in combinations(chosen,2)):
                        raise RuntimeError(("larger packing",removed,chosen))
        print("Removed",t,"candidate counts and frequencies",dict(sorted(hist.items())))
    print("No improvement by replacing at most three blocks in this example.")
if __name__=='__main__': main()
