"""Recheck the 1,771 negative tests and recover a 32-block positive control."""
from pathlib import Path
from itertools import combinations
import subprocess, csv, tempfile
here=Path(__file__).resolve().parent
base=list(map(lambda r:set(map(int,r)),csv.reader((here.parent/'verification/packing32.csv').read_text().splitlines())))
x=3
groups=[sorted(b-{x}) for b in base if x in b]
groups.append(sorted(set(range(43)).difference({x},*groups)))
assert len(groups)==7 and all(len(g)==6 for g in groups)
good=[b for b in base if x not in b and all(b.intersection(g) for g in groups)]
assert len(good)==21
rows=[''.join(str(next(i for i,v in enumerate(g) if v in b)) for g in groups) for b in good]
def call(src,data,args=()):
    with tempfile.TemporaryDirectory() as d:
        cpp=Path(d)/'lift.cpp';exe=Path(d)/'lift'
        cpp.write_text(src)
        subprocess.run(['g++','-std=c++20','-O3',str(cpp),'-o',str(exe)],check=True)
        return subprocess.run([str(exe),*args],text=True,input=data,capture_output=True)
src=(here/'lift.cpp').read_text()
r=call(src,(here.parent/'lemma/sharp23.txt').read_text(),['--pairs'])
assert r.returncode==0 and r.stdout==(here/'attempts.csv').read_text()
trials=list(csv.DictReader(r.stdout.splitlines()))
assert len(trials)==1771 and all(t['lift']=='0' for t in trials)
print('PASS. 1,771 extensions tested, no lift to 33.')
s='\n'.join(rows)+'\n'
r=call(src,s)
assert r.returncode==0 and len(r.stdout.splitlines())==8
assert src.count('solve(6,candidates)')==1
r=call(src.replace('solve(6,candidates)','solve(5,candidates)'),s)
assert r.returncode==1
b=[set(map(int,line.split())) for line in r.stderr.splitlines()[1:]]
assert len(b)==32 and all(len(t)==7 and t<=set(range(43)) for t in b)
assert max(len(y&z) for y,z in combinations(b,2))<=1
print('PASS. The relaxed lift found 32 blocks, with all 496 pairs checked directly.')
