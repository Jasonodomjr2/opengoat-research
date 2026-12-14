"""Check the recorded counters, run controls and optionally replay every search."""
from pathlib import Path
import argparse
import os
import subprocess
import sys
import tempfile
JOBS = {'search': ('0 40 21 12 15 15 6', [14886555, 87872, 0, 87872, 87872, 740540, 94119]), 'triples': ('0 40 21 12 10 16 5', [220211831, 318638, 74215, 5351, 37457, 218461, 27516]), 'pairs': ('40 45 21 12 10 10 5', [70581922, 42346, 15909, 0, 0, 0, 0])}
base=Path(__file__).resolve().parent
def load(key):
    argtext, totals=JOBS[key]
    start,end=map(int,argtext.split()[:2])
    data=[list(map(int,line.split())) for line in (base/(key+'.txt')).read_text().splitlines()]
    assert all(len(r)==8 and all(i>=0 for i in r) for r in data)
    assert [r[0]for r in data]==list(range(start,end))
    assert [sum(row)for row in list(zip(*data))[1:]]==totals
    print(key,len(data),'seeds,',totals[3],'array visits,',totals[4],'column trials.',flush=True)
    return data
def main():
    if not __debug__:raise SystemExit('Use ordinary Python with assertions enabled.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--threads',type=int,default=min(4,os.cpu_count() or 1))
    p.add_argument('--quick',action='store_true',help='check only saved counters and controls')
    opts=p.parse_args()
    if opts.threads<1:p.error('Supply a positive number of threads')
    expected={key:load(key)for key in JOBS}
    for f in ['test-lift.py','guided.py']:
        subprocess.run([sys.executable,str(base/f)],check=True)
    if opts.quick:
        print('PASS for saved counters and controls only.')
        return
    env=dict(os.environ,OMP_NUM_THREADS=str(opts.threads),OMP_STACKSIZE='16M')
    with tempfile.TemporaryDirectory() as tmp:
        for key,(argtext,_) in JOBS.items():
            name='triples' if key=='ninetriples' else key
            exe=Path(tmp)/name
            if not exe.exists():
                subprocess.run(['g++','-O3','-march=native','-std=c++20','-fopenmp',str(base/(name+'.cpp')),'-o',str(exe)],check=True)
            print('Replaying',key,argtext,flush=True)
            result=subprocess.run([str(exe),*argtext.split()],env=env,capture_output=True,text=True)
            if result.returncode or result.stderr:
                raise SystemExit('Search exit %d\n%s'%(result.returncode,result.stderr))
            lines=[line.split()for line in result.stdout.splitlines()]
            assert all(len(line)==9 for line in lines)
            assert sorted([list(map(int,line[:8]))for line in lines])==expected[key]
            print(key,'matched every counter.',flush=True)
    print('PASS for all runs.')
if __name__=='__main__':main()
