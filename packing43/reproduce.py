"""Python 3.10+ and g++ with C++20/OpenMP. No network or extra packages."""
import argparse
from math import comb
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--all",action="store_true",help="also run the split checks, the general-order input and the trade search")
parser.add_argument("--quick",action="store_true",help="only check saved logs, arithmetic, positive control and construction")
parser.add_argument("--threads",type=int,default=min(6,os.cpu_count() or 1))
args = parser.parse_args()
if args.threads<1 or (args.all and args.quick):
    parser.error('Use a positive thread count and select a single mode.')
os.environ['OMP_NUM_THREADS']=str(args.threads)
os.environ['OMP_STACKSIZE']='16M'
sources = {'lemma/unified':(18,44071274,1895958),
           'lemma/split/check23':(18,35395622,1838766),
           'lemma/split/pa23':(11,2573956374,3370292),
           'verification/verify':(11,2573956374,4223)}
def expected(name):
    return root/('verification/full-run.txt' if name=='verification/verify' else name+'.txt')
def audit(name):
    data=[x.split() for x in expected(name).read_text().splitlines()]
    columns,nodes,finished=sources[name]
    assert [int(row[0]) for row in data]==list(range(40))
    assert all(len(r)==columns for r in data)
    if columns==18:
        a=sum(sum(map(int,r[1:-1])) for r in data)
        b=sum(int(r[-1]) for r in data)
        assert sum(int(r[-2]) for r in data)==(12 if name=="lemma/unified" else 0)
    else:
        a=sum(int(r[2]) for r in data)
        b=sum(int(r[-2]) for r in data)
        assert all(int(r[-1])==0 for r in data)
    assert (a,b)==(nodes,finished), (name,a,b)
    print('Log verified',name,a,b,flush=True)
def python(name,compare=None):
    output=subprocess.check_output([sys.executable,str(root/name)],text=True)
    if compare:
        assert output==(root/compare).read_text()
    print(output.splitlines()[0],flush=True)
def run(name,tmp):
    src=root/(name+'.cpp')
    exe=Path(tmp)/src.stem
    print('Compiling and running',name,flush=True)
    start=time.monotonic()
    subprocess.run(['g++','-O3','-march=native','-std=c++20','-fopenmp',str(src),'-o',str(exe)],check=True)
    if name=="verification/trades":
        data=(root/'verification/packing32.csv').read_text()
        output=subprocess.check_output([str(exe)],text=True,input=data)
        assert output==(root/'verification/changes.txt').read_text()
    else:
        output=subprocess.check_output([str(exe)],text=True)
        ordered=sorted(output.splitlines(),key=lambda line:int(line.split()[0]))
        assert ordered==expected(name).read_text().splitlines(),name
    print('Matched complete run',name,round(time.monotonic()-start,2),'s',flush=True)
if not __debug__:
    raise SystemExit("Run without Python optimization to enable all checks.")
for name in sources: audit(name)
python('lemma/sharp23.py')
python('next/test_lift.py')
python('lemma/profiles23.py','lemma/profiles23.txt')
python('lemma/control.py','lemma/control.txt')
python('verification/construct.py')
python('related/check_siblings.py')
python('related/grid_check.py')
hist={int(s.split()[0]):int(s.split()[1]) for s in (root/'verification/changes.txt').read_text().splitlines() if s[0].isdigit()}
assert sum(hist.values())+32==comb(43,7)
for s in (root/'verification/changes.txt').read_text().splitlines():
    if s.startswith('deletions'):
        w=s.split()
        t=int(w[1])
        assert int(w[3])==comb(32,t)
        assert int(w[7])==sum(n*comb(32-d,t-d) for d,n in hist.items() if d<=t)
if not args.quick:
    with tempfile.TemporaryDirectory() as tmp:
        run('lemma/unified',tmp)
        if args.all:
            for name in list(sources)[1:]+['verification/trades']:run(name,tmp)
print('PASS', 'quick checks only' if args.quick else ('all runs' if args.all else 'main lemma and quick checks'))
