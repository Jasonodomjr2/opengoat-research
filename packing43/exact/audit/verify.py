"""Recheck the 21-row cases used in the paper with direct clique enumeration."""
import argparse
import csv
from itertools import combinations
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RUNS = {
    'six': ('0 40 21 12 15 15 6', [31271649,146074,0,146074,1022518,3457280,1844543]),
    'five': ('0 40 21 12 11 16 5', [1301972020,177482198,31766,10538,73766,439508,387176]),
}

def build(name, tmp):
    exe = Path(tmp) / name
    subprocess.run(['g++','-O3','-march=native','-std=c++20','-fopenmp',
                    str(HERE/(name+'.cpp')),'-o',str(exe)],check=True)
    return exe

def control(tmp):
    path = HERE.parents[1] / 'verification/packing32.csv'
    blocks = [set(map(int,r)) for r in csv.reader(path.read_text().splitlines())]
    pencil = [b for b in blocks if 3 in b]
    missed = set(range(43)).difference(*pencil)
    rows = [b for b in blocks if 3 not in b and len(missed & b) == 1]
    assert len(rows)==21 and len(pencil)==6
    base = pencil + rows
    data = ''.join(' '.join(map(str,sorted(b)))+'\n' for b in base)
    result = subprocess.check_output([build('control',tmp)],input=data,text=True)
    found = base + [set(map(int,l.split())) for l in result.splitlines()]
    assert len(found)==32 and all(len(b)==7 and b<=set(range(43)) for b in found)
    assert all(len(a&b)<=1 for a,b in combinations(found,2))
    print('Control passed. Recovered 32 blocks and compared all 496 pairs.',flush=True)

def main():
    if not __debug__:
        raise SystemExit('Enable assertions.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--threads',type=int,default=4)
    parser.add_argument('--quick',action='store_true')
    args = parser.parse_args()
    if args.threads < 1:
        parser.error('Use a positive thread count.')
    env = dict(os.environ,OMP_NUM_THREADS=str(args.threads),OMP_STACKSIZE='32M')
    with tempfile.TemporaryDirectory() as tmp:
        control(tmp)
        if not args.quick:
            exe = build('audit',tmp)
        for key,(params,expected) in RUNS.items():
            data = (HERE / (key+'.txt')).read_text().splitlines()
            rows = [list(map(int,s.split())) for s in data]
            assert all(len(r)==8 and min(r)>=0 and r[5]==7*r[4] for r in rows)
            assert [r[0] for r in rows]==list(range(40))
            assert [sum(c) for c in list(zip(*rows))[1:]]==expected
            print(key,expected[3],'array visits,',expected[4],'column trials.',flush=True)
            if args.quick:
                continue
            r = subprocess.run([exe,*params.split()],env=env,text=True,capture_output=True)
            if r.returncode or r.stderr:
                raise SystemExit(f'Unexpected exit {r.returncode}: {r.stderr}')
            raw = [s.split() for s in r.stdout.splitlines()]
            assert all(len(line)==9 for line in raw)
            assert sorted(list(map(int,line[:-1])) for line in raw)==rows
            print('Matched every recorded counter for',key,flush=True)
    print('PASS for controls and saved counts only.' if args.quick else 'PASS for both full runs.')

if __name__=='__main__':
    main()
