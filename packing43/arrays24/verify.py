"""Reproduce the 24-row classification and its explicit relabelings."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RUNS = {
    'six': ('0 40 24 15 18 18 6', [1034512, 0, 0, 0]),
    'five': ('0 40 24 15 12 19 5', [397393215, 22488308, 214, 4]),
}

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
    for path,out in [(HERE.parent/'exact/profiles.py','profiles.txt'),(HERE/'iso.py','maps.txt')]:
        result = subprocess.check_output([sys.executable,str(path)],text=True)
        assert result==(path.parent/out).read_text()
        print(result,end='',flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'enumerate'
        if not args.quick:
            subprocess.run(['g++','-O3','-march=native','-std=c++20','-fopenmp',
                            str(HERE/'all.cpp'),'-o',str(exe)],check=True)
        for key,(params,expected) in RUNS.items():
            rows = [list(map(int,s.split())) for s in (HERE/(key+'.txt')).read_text().splitlines()]
            assert all(len(r)==5 and min(r)>=0 for r in rows)
            assert [r[0] for r in rows]==list(range(40))
            assert [sum(c) for c in list(zip(*rows))[1:]]==expected
            print(key,expected[3],'saved visits with 24 rows.',flush=True)
            if args.quick:
                continue
            result = subprocess.run([exe,*params.split()],env=env,text=True,capture_output=True,check=True)
            raw = [s.split() for s in result.stdout.splitlines()]
            assert all(len(line)==6 for line in raw)
            assert sorted(list(map(int,line[:-1])) for line in raw)==rows
            output = (HERE/'all.out').read_text() if key=='five' else ''
            assert sorted(l.split() for l in result.stderr.splitlines())==sorted(l.split() for l in output.splitlines())
            print('Matched counters and arrays for',key,flush=True)
    print('PASS for saved data only.' if args.quick else 'PASS for the complete enumeration.')

if __name__=='__main__':
    main()
