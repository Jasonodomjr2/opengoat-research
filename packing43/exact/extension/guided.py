"""A positive control for normalization, the triple search and the final lift.

Use the known 32-block packing as a guide.  Permit its 16 leave edges in 21
rows and ask to restore five more blocks after putting back the six petals.
Filter the permutation recursion to one path (constructed independently
below), enumerate all remaining nonpermutations, and check the returned
packing without using the C++ pair tests.
"""
from itertools import permutations, combinations
from pathlib import Path
import csv
import subprocess
import tempfile

here=Path(__file__).resolve().parent
b=[set(map(int,r)) for r in csv.reader((here/'packing32.csv').read_text().splitlines())]
x=3
p=[c-{x} for c in b if x in c]
assert len(p)==6
u=set(range(43)).difference({x},*p)
a=[c for c in b if x not in c and len(c&u)==1]
assert len(a)==21 and sum(not(c&e) for c,e in combinations(a,2))==16
m=next(v for v in range(43) if sum(v in c for c in a)==5 and
       sum(all(bool(r&s) for s in a if v in s) for r in a if v not in r)==12)
G=p+[u]
g=next(g for g in G if m in g)
G.remove(g)
pick=[c for c in a if m in c]
T={k:[] for k in sorted(g-{m})}
for c in a:
    if m in c: continue
    t=tuple(next((i+1 for i,s in enumerate(pick) if c&s&col),0) for col in G)
    if len(set(t))==6:T[next(iter(c&g))].append(t)
P=list(permutations(range(6)))
index={p:i for i,p in enumerate(P)}
maxlen=max(map(len,T.values()))
assert maxlen>=3
def canonical():
    for k,A in T.items():
        if len(A)!=maxlen:continue
        for a,b,c in permutations(A,3):
            for marks in P[:120]:
                def code(z):
                    out=[None]*6
                    for v,w in zip(a,z):out[marks[v]]=marks[w]
                    return index[tuple(out)]
                seed=[0,code(b),code(c)]
                rest=sorted(code(z)for z in A if z not in (a,b,c))
                groups=sorted((sorted(map(code,L))for j,L in T.items()if j!=k),key=lambda L:(-len(L),L))
                yield seed+rest+sum(groups,[]),[len(A)]+list(map(len,groups))
path,sizes=min(canonical())
assert len(path)==12
print('Normalized twelve permutations',path,'with classes',sizes,flush=True)
code=(here/'triples.cpp').read_text()
def replace(old,new):
    global code
    assert code.count(old)==1
    code=code.replace(old,new)
replace('if(i<=prev||','if(i!=guide[n])continue; if(i<=prev||')
replace('        nodes[n]++;\n        if(!left)', '        const int guide[]={' + ','.join(map(str,path)) + '}; const int groups[]={' + ','.join(map(str,sizes))+'}; if(sizes[group]!=groups[group])return;\n        nodes[n]++;\n        if(!left)')
replace('a.run(roots[k]);','if(roots[k]!=array<int,3>{'+','.join(map(str,path[:3]))+'})return; a.run(roots[k]);')
replace('lift.init(nr,27-nr,0,false);','lift.init(nr,26-nr,0,false);')
replace('j<27-nr','j<26-nr')
with tempfile.TemporaryDirectory() as d:
    src=Path(d)/'guided.cpp'
    src.write_text(code)
    exe=Path(d)/'guided'
    subprocess.run(['g++','-I',str(here),'-std=c++20','-O1',str(src),'-o',str(exe)],check=True)
    proc=subprocess.run([str(exe),'0','40','21','16','12','12','5'],capture_output=True,text=True)
    assert proc.returncode==2 and proc.stderr.startswith('WITNESS omit '),proc
    info,vals=proc.stderr.splitlines()
    omit=int(info.split()[-1])
    V=[{i for i in range(42)if int(z)&(1<<i)} for z in vals.split()]
    V.extend(set(range(6*j,6*j+6))|{42}for j in range(7)if j!=omit)
    assert len(V)==32 and all(len(L)==7 for L in V)
    assert all(len(L&H)<=1 for L,H in combinations(V,2))
    print('Recovered 32 blocks and checked all 496 pairs.')
