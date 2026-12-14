from itertools import permutations, combinations
from collections import Counter
from pathlib import Path
def witness(A,B):
    bytail={r[1:]:r[0] for r in B if r[0]!='5'}
    for mark in permutations('12345'):
        tr=str.maketrans('12345',''.join(mark))
        T=[(r[0],r[1:].translate(tr)) for r in A if r[0]!='5']
        for col in permutations(range(6)):
            g={'5':'5'}
            for k,t in T:
                h=bytail.get(''.join(t[j]for j in col))
                if h is None or h!=g.setdefault(k,h): break
            else:
                rest=iter(sorted(set('012345')-set(g.values())))
                h0=''.join(g[x] if x in g else next(rest) for x in '012345')
                if len(set(h0))!=6:continue
                assert {h0[int(r[0])]+''.join(r[j+1].translate(tr) for j in col)for r in A}==set(B)
                return h0, ''.join(mark), ''.join(str(j+1)for j in col)
def main():
    fam=[l.split()[1:] for l in Path(__file__).with_name("all.out").read_text().splitlines()]
    assert len(fam)==4
    for j,A in enumerate(fam):
        assert len(A) == len(set(A)) == 24 and all(len(r) == 7 and set(r) <= set("012345") for r in A)
        pairs=Counter(sum(u==v for u,v in zip(r,s))for r,s in combinations(A,2))
        assert pairs=={0:14,1:262}
        result = witness(A, fam[0])
        assert result is not None
        print(j, *result)
if __name__=='__main__':main()
