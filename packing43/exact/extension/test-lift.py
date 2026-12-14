"""Recover a 32-block packing and independently inspect all of its pairs."""
import csv
from pathlib import Path
from itertools import combinations
import subprocess
import tempfile

here = Path(__file__).resolve().parent
source = here / 'packing32.csv'
if not source.exists():
    source = here.parent / 'verification/packing32.csv'
blocks = [set(map(int,r)) for r in csv.reader(source.read_text().splitlines())]
x = 3
petals = [sorted(b-{x}) for b in blocks if x in b]
unused = sorted(set(range(43)).difference({x},*petals))
groups = petals+[unused]
rows = [''.join(str(next(i for i,v in enumerate(g) if v in b)) for g in groups)
        for b in blocks if x not in b and len(b.intersection(unused)) == 1]
assert len(rows)==21 and all(len(r)==7 for r in rows)
with tempfile.TemporaryDirectory() as d:
    exe = Path(d)/'check-lift'
    subprocess.run(['g++','-O3','-std=c++20',str(here/'check-lift.cpp'),'-o',str(exe)],check=True)
    def run(size):
        return subprocess.run([str(exe),str(size)],input='\n'.join(rows)+'\n',
                              capture_output=True,text=True,check=True).stdout
    packed = [set(map(int,r.split())) for r in run(32).splitlines()]
    assert len(packed)==32
    assert all(len(b)==7 and b<=set(range(43)) for b in packed)
    assert all(len(a&b)<=1 for a,b in combinations(packed,2))
    print('Found 32 valid blocks from the 21-row seed and verified all 496 pairs.')
    assert run(33)=='none\n'
    print('No lift to 33 blocks at point-degree cap 6.')
