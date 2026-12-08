"""Replay all single-vertex, singleton-propagation splits on one archived timeout."""
import argparse
import csv
import hashlib
import io
import math
import random
from collections import deque
from pathlib import Path
from zipfile import ZipFile

NAME = 'midrange-n640-d4.7-s1'
DIGEST = '039724260e6d4702305dd106b0352f6ed0efbcb4d95912b2e7d5d3c069d38c9b'


def graph():
    n = 640
    seed_text = 'OpenGoat three-color difficulty series v1 | midrange | 1 | 640 | 4.7'
    seed = int.from_bytes(hashlib.sha256(seed_text.encode()).digest()[:8], 'big')
    rng = random.Random(seed)
    step = math.log1p(-4.7 / (n - 1))
    rows = [set() for _ in range(n)]
    for v in range(1, n):
        u = int(math.log1p(-rng.random()) / step)
        while u < v:
            rows[u].add(v)
            rows[v].add(u)
            u += 1 + int(math.log1p(-rng.random()) / step)
    digest = hashlib.sha256(n.to_bytes(4, 'little'))
    for row in rows:
        digest.update(sum(1 << u for u in row).to_bytes((n + 7) // 8, 'little'))
    assert digest.hexdigest() == DIGEST
    return rows


def peel(rows):
    active = set(range(len(rows)))
    removed = []
    while True:
        v = next((v for v in sorted(active) if len(rows[v] & active) < 3), None)
        if v is None:
            return active, removed
        active.remove(v)
        removed.append(v)


def scan(rows, active):
    best = 0
    champions = []
    for pivot in sorted(active):
        for color in range(3):
            masks = {v: 7 for v in active}
            masks[pivot] = 1 << color
            pending = deque([pivot])
            while pending:
                v = pending.popleft()
                for u in rows[v] & active:
                    old = masks[u]
                    masks[u] &= ~masks[v]
                    assert masks[u], 'inconsistent branch'
                    if masks[u] != old and masks[u].bit_count() == 1:
                        pending.append(u)
            changed = sum(mask != 7 for mask in masks.values())
            assert changed == 1 + len(rows[pivot] & active)
            if changed > best:
                best = changed
                champions = [pivot]
            elif changed == best and pivot not in champions:
                champions.append(pivot)
    return best, champions


def lean_array(values):
    return '#[' + ','.join(map(str, values)) + ']'


def emit_data(rows, removed):
    return ('-- Generated from the frozen labeled graph. See check_graph.py.\n'
            'namespace HalvingInstance\n'
            'def rows : Array (List Nat) := #[\n' +
            ',\n'.join(str(sorted(row)) for row in rows) + '\n]\n' +
            'def removed : Array Nat := ' + lean_array(removed) +
            '\nend HalvingInstance\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, help='original Three_Color_Difficulty_Ladder.zip')
    parser.add_argument('--emit', type=Path, help='write Lean adjacency and removal certificate')
    args = parser.parse_args()
    if args.archive:
        with ZipFile(args.archive) as z:
            name = 'Three_Color_Difficulty_Ladder/results/per_graph.csv'
            with z.open(name) as f:
                archived = next(r for r in csv.DictReader(io.TextIOWrapper(f)) if r['graph'] == NAME)
        assert archived['sha256'] == DIGEST
        assert archived['status'] == 'both timed out all trials'
    rows = graph()
    core, removed = peel(rows)
    data = emit_data(rows, removed)
    if args.emit:
        args.emit.write_text(data)
    else:
        assert Path(__file__).with_name('InstanceData.lean').read_text() == data
    print(NAME, DIGEST)
    print('edges:', sum(map(len, rows)) // 2)
    for label, active in [('full', set(range(len(rows)))), ('3-core', core)]:
        best, champions = scan(rows, active)
        print(f'{label}: {len(active)} vertices, {3*len(active)} branches, '
              f'best {best}, target {(len(active)+1)//2}, pivots {champions}')


if __name__ == '__main__':
    main()
