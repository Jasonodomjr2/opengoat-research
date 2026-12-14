"""Replay the finite parts of the proposed A(43,12,7) upper bound."""
from pathlib import Path
import argparse
import subprocess
import sys

base = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit('Use Python with assertions enabled.')
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--quick',action='store_true',help='saved counters and controls only')
p.add_argument('--threads',type=int,default=4)
p.add_argument('--audit',action='store_true',help='also check the second test of Lemma B')
a = p.parse_args()
if a.threads < 1:
    p.error('Use a positive thread count.')
programs = ['reproduce.py','exact/extension/verify.py']
if a.quick or a.audit:
    programs.append('exact/audit/verify.py')
for program in programs:
    print('Running',program,flush=True)
    args = [sys.executable,str(base/program),'--threads',str(a.threads)]
    if a.quick:
        args.append('--quick')
    subprocess.run(args,cwd=base,check=True)
if a.quick:
    print('PASS for recorded counters and controls. Exhaustive searches were skipped.')
else:
    print('PASS for the finite searches of Lemmas A and B.' +
          (' The audit replay also matched.' if a.audit else ''))

