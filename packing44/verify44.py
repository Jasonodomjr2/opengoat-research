#!/usr/bin/env python3
"""Verify A(44,12,7)=38 using the pinned Lean environment of packing43/lean35."""
import argparse
from collections import Counter
import csv
import hashlib
from itertools import combinations
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
P43 = HERE.parent / 'packing43' / 'lean35'
STANDARD = 'propext, Classical.choice, Quot.sound'


def require(ok, note):
    if not ok:
        raise ValueError(note)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_example():
    with (HERE / 'packing38.csv').open() as f:
        rows = [list(map(int, row)) for row in csv.reader(f)]
    require(len(rows) == 38, 'Expected 38 blocks')
    for row in rows:
        require(len(row) == len(set(row)) == 7 and set(row) <= set(range(44)),
                'Invalid block ' + str(row))
    source = (HERE / 'Witness44.lean').read_text()
    literals = re.findall(r'^  [|] (\d+) => [{]([\d,]+)[}]$', source, re.M)
    require(literals == [(str(i), ','.join(map(str, row))) for i, row in enumerate(rows)],
            'CSV and Lean witness differ')
    words = [sum(1 << i for i in row) for row in rows]
    dist = Counter((a ^ b).bit_count() for a, b in combinations(words, 2))
    require(dist == {12: 672, 14: 31}, 'Unexpected distance distribution')
    pairs = [p for row in rows for p in combinations(sorted(row), 2)]
    require(len(set(pairs)) == len(pairs) == 798, 'Repeated pair of points')
    print('CSV matches the Lean witness. 38 blocks, 798 distinct point pairs.')
    print('703 block pairs. 672 at distance 12 and 31 at distance 14.')


def check_sources(imports):
    with (P43 / 'kernelAudit.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    require(len(rows) == len({r['module'] for r in rows}) == 373, 'Incomplete dependency list')
    for r in rows:
        name = r['module']
        file = P43 / (name + '.lean')
        require(digest(file) == r['sha256_of_lean_source'], 'Source mismatch: ' + name)
        if name == 'Exact43':
            continue  # rebuilt below
        obj = imports / (name + '.olean')
        require(obj.is_file(), 'Build the 43-point proof first. Missing ' + name)
        stamp = imports / (name + '.sha256')
        if stamp.exists():
            require(stamp.read_text().strip() == digest(file) + ' ' + digest(obj),
                    'Stale build: ' + name)
    print('All 373 Lean source hashes match the 43-point audit.')


def run(args, *, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout.rstrip())
    result.check_returncode()
    require('sorryAx' not in result.stdout and 'native_decide' not in result.stdout,
            'Unexpected assumptions')
    return result.stdout


def check_lean(imports):
    with tempfile.TemporaryDirectory(prefix='packing44-') as directory:
        build = Path(directory)
        env = dict(os.environ, LEAN_NUM_THREADS='1')
        env['LEAN_PATH'] = os.pathsep.join([directory, str(imports), env.get('LEAN_PATH', '')])
        version = run(['lean', '--version'], cwd=HERE, env=env)
        require('version 4.36.0,' in version, 'Expected Lean 4.36.0')
        for name, source in [('Exact43', P43), ('Witness44', HERE), ('Exact44', HERE)]:
            print('Compiling', name, digest(source / (name + '.lean')))
            report = run(['lean', '-j1', '-s24000', '-o', str(build / (name + '.olean')),
                          name + '.lean'], cwd=source, env=env)
            if name == 'Exact43':
                require(f"'Packing43.maximum' depends on axioms: [{STANDARD}]" in report,
                        'Unexpected assumptions for the 43-point upper bound')
            if name == 'Exact44':
                for thm in ['exists38', 'point_deletion', 'packing44_le38', 'no39', 'maximum', 'A44']:
                    expected = 'propext, Quot.sound' if thm == 'exists38' else STANDARD
                    require(f"'Packing44.{thm}' depends on axioms: [{expected}]" in report,
                            'Unexpected assumptions for ' + thm)
            replay = run(['leanchecker', '--verbose', name], cwd=build, env=env)
            require('replaying ' + name in replay, 'No replay confirmation for ' + name)
    print('PASS: A(44,12,7) = 38. All three modules compiled and passed kernel replay.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--imports', type=Path, default=P43 / 'kernel-build',
                        help='Directory of checked .olean imports from the 43-point proof')
    parser.add_argument('--example-only', action='store_true',
                        help='Check the CSV and Lean literals without invoking Lean')
    args = parser.parse_args()
    check_example()
    if not args.example_only:
        check_sources(args.imports.resolve())
        check_lean(args.imports.resolve())
