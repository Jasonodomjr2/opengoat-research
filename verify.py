"""Build six-profile one-hot circuits and verify them on all 64 promised inputs."""
from collections import Counter
from itertools import combinations
from random import Random
import argparse
import json

FULL = 63
BITS = tuple(1 << i for i in range(6))
HALVES = tuple(sum(s) for s in combinations(BITS, 3) if 1 in s)
INPUTS = tuple(sum(1 << (8*r+c) for r in range(8) for c in range(8)
                   if (r if i < 8 else c+8) == i) for i in range(16))


def pieces(mask):
    return [b for b in BITS if b & mask]


class Dictionary:
    """Each entry in steps is one binary OR of two previously available masks."""
    def __init__(self):
        self.ready = set(BITS)
        self.steps = []

    def join(self, a, b):
        assert a in self.ready and b in self.ready
        m = a | b
        if m not in self.ready:
            self.steps.append((a, b))
            self.ready.add(m)
        return m


def dictionary(columns):
    targets = sorted(set(columns) - {0, FULL})
    for half in HALVES:
        plan = Dictionary()
        for block in (half, FULL ^ half):
            needed = {m & block for m in targets}
            pairs = sorted(m for m in needed if m.bit_count() == 2)
            if block in needed and not pairs:
                pairs.append(sum(pieces(block)[:2]))
            for pair in pairs:
                plan.join(*pieces(pair))
            if block in needed:
                plan.join(pairs[0], block ^ pairs[0])
        for m in targets:
            if m not in plan.ready:
                plan.join(m & half, m & (FULL ^ half))
        if len(plan.steps) <= 15:
            return plan, 'triple split'

    missing = {FULL ^ m for m in targets}
    singles = sorted(x for x in missing if x.bit_count() == 1)
    edges = sorted(x for x in missing if x.bit_count() == 2)
    assert len(singles) + len(edges) == len(targets) == 8
    plan = Dictionary()
    if len(singles) == 2:
        a, b = singles
        c, d, e, f = pieces(FULL ^ (a | b))
        assert set(edges) == {x | y for x, y in combinations([c,d,e,f], 2)}
        ab, cd, ef = plan.join(a,b), plan.join(c,d), plan.join(e,f)
        rest = plan.join(cd, ef)
        plan.join(a, rest)
        plan.join(b, rest)
        plan.join(ab, cd)
        plan.join(ab, ef)
        for x in (c,d):
            triple = plan.join(ab,x)
            for y in (e,f):
                plan.join(triple,y)
        method = 'four-vertex clique'
    else:
        assert len(singles) in (5,6)
        chosen = edges[0]
        p,q,r,s = pieces(FULL ^ chosen)
        blocks = [chosen, p|q, r|s]
        for block in blocks:
            plan.join(*pieces(block))
        for x,y in combinations(blocks,2):
            plan.join(x,y)
        for x in singles:
            block = next(b for b in blocks if b & x)
            plan.join(FULL ^ block, block ^ x)
        for edge in edges:
            m = FULL ^ edge
            if m not in plan.ready:
                block = next(b for b in blocks if b & m == b)
                x,y = pieces(m ^ block)
                plan.join(plan.join(block,x), y)
        method = 'three matched pairs'
    assert set(targets) <= plan.ready and len(plan.steps) <= 15
    return plan, method


def emit(groups, columns, flipped=False):
    """Map a logical dictionary to a topologically ordered list of physical gates."""
    gates = []
    def gate(op, a, b):
        gates.append((op,a,b))
        return 15 + len(gates)

    def union(wires):
        head, *tail = wires
        for wire in tail:
            head = gate('or', head, wire)
        return head

    row_base, col_base = (8,0) if flipped else (0,8)
    lookup = {bit: union([row_base+i for i in group])
              for bit,group in zip(BITS,groups)}
    plan, method = dictionary(columns)
    for a,b in plan.steps:
        lookup[a|b] = gate('or',lookup[a],lookup[b])
    terms = [col_base+j if m == FULL else gate('and',col_base+j,lookup[m])
             for j,m in enumerate(columns) if m]
    out = union(terms) if terms else gate('and',0,1)
    return gates,out,method


def transpose(rows):
    return tuple(sum(((r >> j) & 1) << i for i,r in enumerate(rows)) for j in range(8))


def build(rows):
    for side, profiles in ((False, rows), (True,transpose(rows))):
        parts = {}
        for i,r in enumerate(profiles):
            parts.setdefault(r,[]).append(i)
        groups = list(parts.values())
        if len(groups) > 6:
            continue
        while len(groups) < 6:
            group = next(g for g in groups if len(g) > 1)
            groups.append([group.pop()])
        columns = [sum(b for b,g in zip(BITS,groups) if profiles[g[0]] & (1<<j))
                   for j in range(8)]
        return emit(groups, columns, side)
    raise ValueError('this table has more than six distinct rows and columns')


def replay(rows, result):
    gates,out,_ = result
    values = list(INPUTS)
    for op,a,b in gates:
        assert op in ('and','or') and 0 <= a < len(values) and 0 <= b < len(values)
        values.append(values[a] | values[b] if op == 'or' else values[a] & values[b])
    assert 0 <= out < len(values) and len(gates) <= 32
    assert values[out] == sum(r << (8*i) for i,r in enumerate(rows))


def audit():
    methods = Counter()
    maximum = 0
    dense = [m for m in range(64) if m.bit_count() in (4,5)]
    groups = [[0,6],[1,7],[2],[3],[4],[5]]
    for columns in combinations(dense,8):
        rows = [sum(((m >> i) & 1) << j for j,m in enumerate(columns)) for i in range(6)]
        result = emit(groups, columns)
        replay(rows + rows[:2], result)
        methods[result[2]] += 1
        maximum = max(maximum,len(result[0]))
    assert sum(methods.values()) == 203490
    print('Dense families:', dict(methods), 'maximum gates:', maximum)
    rng = Random(20261207)
    for i in range(3000):
        palette = [rng.randrange(256) for _ in range(6)]
        rows = [rng.choice(palette) for _ in range(8)]
        if i % 2:
            rows = transpose(rows)
        replay(rows,build(rows))
    for rows in [[0]*8,[255]*8,[0,255]*4]:
        replay(rows,build(rows))
    print('3000 seeded tables and three boundary cases passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so the gate and output checks are enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rows', nargs='*', help='eight hexadecimal row bytes, least significant bit = first column')
    args = parser.parse_args()
    if args.rows:
        rows = [int(m,16) for m in args.rows]
        if len(rows) != 8 or any(r < 0 or r > 255 for r in rows):
            parser.error('expected eight hexadecimal bytes')
        result = build(rows)
        replay(rows,result)
        print(json.dumps({'gates':result[0], 'output':result[1], 'size':len(result[0])}))
    else:
        audit()
