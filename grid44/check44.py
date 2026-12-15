"""Integer checks for the 44 by 44 Zarankiewicz note, Python 3.10+.
Project direction by Jasonodomjr2. Mathematical work and code by ChatGPT.
Run python3 check44.py. This checks the exhibit and the numerical reductions.
The packing input and the reductions from incidence geometry are separate.
"""
import csv
from itertools import combinations
from pathlib import Path
from collections import Counter

# Ternary lift in the project's packing43/verification/construct.py
# (commit 67a6cd69ace3258c265514ddee104bd0fb337934), based on Baker's design.
SHIFTS = ('0000000', '0001020', '2002010', '0002212', '0211210',
          '1001221', '0121020', '2011020', '0211001', '2012211',
          '0200011', '1022212', '0120112', '2021021', '0001212')

def require(cond):
    if not cond:
        raise ValueError("failed check")

def exhibit():
    rows=[]
    for i,mask in enumerate(SHIFTS,1):
        idx=[j for j in range(1,16) if (i&j).bit_count()%2==0]
        for s in range(3):
            rows.append({3*(j-1)+(s+int(a))%3 for j,a in zip(idx,mask,strict=True)})
    require(len(rows)==45 and all(len(b)==7 and min(b)>=0 and max(b)<45 for b in rows))
    require(all(sum(x in b for b in rows)==7 for x in range(45)))
    require(all(len(r&s)<=1 for r,s in combinations(rows,2)))
    c=min(rows[0])
    return [[int(j in b) for j in range(45) if j!=c] for b in rows[1:]]

def verify(A):
    require(len(A)==44 and all(len(r)==44 and set(r)<={0,1} for r in A))
    require(sum(map(sum,A))==302)
    for B in (A,list(zip(*A))):
        require(Counter(map(sum,B))=={6:6,7:38})
        require(all(sum(a*b for a,b in zip(r,s))<=1 for r,s in combinations(B,2)))
    print("PASS 302 ones, 946 row pairs and 946 column pairs checked.")

def arithmetic():
    tests=[(0,1,15,-9),(1,2,14,-6),(2,3,15,-3)]
    for j,z,a,b in tests:
        def slack(x,t):
            return z*(x-j)*(x-j-1)+a*t+b*(t>0)-4*x*t
        require(all(slack(x,0)>=0 for x in range(45)))
        margins=[min(slack(x,t) for x in range(8-t)) for t in range(1,8)]
        require(min(margins)>=0)
        print("PASS inequality", j+1,"minimum slacks",margins)
    # After orienting E >= F, h<=15 and E<=44*(44-7)=1628.
    # For each h and E maximize the RHS over 1<=q<=F<=E,
    # subject to the necessary transposed bound. Prune via the summed test.
    candidates=set()
    for h in range(1,16):
        j,z,a,b=tests[0 if h<=7 else 1 if h<=12 else 2]
        for E in range(h,44*37+1):
            def gap(F,q):
                return (z*(h*(h-1)-2*j*(7*h+E)+44*j*(j+1))
                        +a*(5+F)+b*(5+q)-4*(6*E-h))
            if gap(E,1)<0:
                continue  # a>0, b<0
            for F in range(1,E+1):
                for q in range(1,min(39,F)+1):
                    if gap(F,q)>=0 and 5*F<=(q-1)*(E+5):
                        candidates.add((h,E,F,q))
    require(candidates=={(7,7,7,4)})
    print("PASS surviving (h,E,F,q) before symmetry", sorted(candidates))
    # E=F, so the reverse orientation must also have q'=p=4.
    require(3*12-2*(12-9)==30<35)
    print("PASS final obstruction 30 < 35")

if __name__=='__main__':
    with Path(__file__).with_name('matrix44.csv').open(newline='') as f:
        A=[list(map(int,row)) for row in csv.reader(f)]
    require(A==exhibit())
    verify(A)
    arithmetic()
