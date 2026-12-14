#!/usr/bin/env python3
"""Build the exact kernel proof from Lean sources with no native plugins.
Run from 'lake env' using the Lean and mathlib versions pinned in this directory.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from pathlib import Path
import hashlib, os, re, subprocess, sys

root = Path(__file__).resolve().parent
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs', type=int, default=2)
parser.add_argument('--replay', action='store_true', help='replay each compiled module with leanchecker')
parser.add_argument('--replay-only', action='store_true', help='replay an existing kernel-build directory')
parser.add_argument('--list', action='store_true', help='print the dependency order only')
parser.add_argument('--module', default='Exact43', help='top-level theorem module')
parser.add_argument('--also', action='append', default=[], help='add a second top-level module')
args = parser.parse_args()
if args.jobs < 1:
    parser.error('--jobs must be positive')
build = root / 'kernel-build'
deps = {}
def visit(module):
    if module in deps:
        return
    if not re.fullmatch(r'[a-zA-Z0-9_]+', module):
        raise ValueError('Unexpected local module name: ' + module)
    path = root / (module + '.lean')
    content = path.read_text()
    if re.search(r'\bnative_decide\b|\bsorry\b|^axiom\s', content, re.M):
        raise ValueError('Unexpected native computation or assumption in ' + path.name)
    deps[module] = []
    for d in re.findall(r'^import\s+([.a-zA-Z0-9_]+)', content, re.M):
        if d.split('.')[0] in ('Mathlib', 'Std', 'Init', 'Lean'):
            continue
        deps[module].append(d)
        visit(d)
targets = [args.module, *args.also]
for target in targets:
    visit(target)
if args.list:
    print(*TopologicalSorter(deps).static_order(), sep='\n')
    sys.exit(0)
build.mkdir(exist_ok=True)
env = os.environ.copy()
env['LEAN_PATH'] = str(build) + os.pathsep + env.get('LEAN_PATH', '')
env['LEAN_NUM_THREADS'] = '1'
def job(module):
    out = build / (module+'.olean')
    stamp = build / (module+'.sha256')
    def fingerprint():
        return ' '.join(hashlib.sha256(f.read_bytes()).hexdigest()
                        for f in (root / (module+'.lean'),out))
    if args.replay_only:
        if not stamp.exists() or stamp.read_text() != fingerprint():
            raise ValueError('Stale or missing build for ' + module + '. Rebuild from source.')
    else:
        cmd = ['lean','-j1','-o',str(out),module+'.lean']
        with (build / (module+'.check')).open('w') as log:
            subprocess.run(cmd, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        if module == 'Exact43':
            output = (build / 'Exact43.check').read_text()
            for decl in ['A43','maximum','exact32','packing43_le32']:
                if ("'Packing43." + decl + "' depends on axioms: [propext, Classical.choice, Quot.sound]") not in output:
                    raise ValueError('Check the axiom report for ' + decl)
        stamp.write_text(fingerprint())
    if not out.exists():
        raise FileNotFoundError(out)
    if args.replay or args.replay_only:
        with (build / (module+'.replay')).open('w') as log:
            subprocess.run(['leanchecker','--verbose',module], env=env, stdout=log,
                           stderr=subprocess.STDOUT, check=True)
        if ('replaying ' + module) not in (build / (module+'.replay')).read_text():
            raise ValueError('Missing leanchecker confirmation for ' + module)
    return module
sorter = TopologicalSorter(deps)
sorter.prepare()
done = 0
with ThreadPoolExecutor(args.jobs) as pool:
    active = {}
    ready = []
    while sorter.is_active():
        ready.extend(sorter.get_ready())
        while len(active) < args.jobs and ready:
            m = ready.pop(0)
            active[pool.submit(job,m)] = m
        for f in wait(active,return_when=FIRST_COMPLETED).done:
            m = active.pop(f)
            try:
                f.result()
            except Exception:
                print('Failure in',m,'— inspect logs in',build,file=sys.stderr)
                raise
            sorter.done(m)
            done += 1
            print(f'[{done}/{len(deps)}] checked {m}',flush=True)
if not args.replay_only:
    for m in targets:
        print((build/(m+'.check')).read_text())
print('All requested Lean checks passed.')

