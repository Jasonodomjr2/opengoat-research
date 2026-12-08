"""Construct one-hot circuit certificates. Inputs 0..7 are rows, 8..15 columns."""
from collections import Counter
from itertools import combinations
from functools import reduce
import argparse
import json
from pathlib import Path


def indices(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def transpose(rows):
    return tuple(sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(8))


class Circuit:
    def __init__(self):
        self.gates = []
        self.cache = {}
        self.out = None

    def gate(self, op, *wires):
        key = (op, tuple(sorted(wires)))
        if key not in self.cache:
            self.cache[key] = 16 + len(self.gates)
            self.gates.append(key)
        return self.cache[key]

    def union(self, wires):
        wires = list(dict.fromkeys(w for w in wires if w is not None))
        return reduce(lambda a, b: self.gate('or', a, b), wires) if wires else None

    def finish(self, out):
        self.out = self.gate('or') if out is None else out
        # Remove unused branches of complete dictionaries.
        needed = {self.out}
        for i in reversed(range(len(self.gates))):
            if 16 + i in needed:
                needed.update(self.gates[i][1])
        remap = {i: i for i in range(16)}
        trimmed = []
        for i, (op, wires) in enumerate(self.gates, 16):
            if i in needed:
                remap[i] = 16 + len(trimmed)
                trimmed.append([op, [remap[w] for w in wires]])
        return {'gates': trimmed, 'out': remap[self.out]}


def check(rows, circuit):
    """Independent scalar replay of every promised input, including topology checks."""
    for r in range(8):
        for c in range(8):
            values = [i == r for i in range(8)] + [j == c for j in range(8)]
            for op, wires in circuit['gates']:
                assert op in ('and', 'or') and len(wires) <= 2
                assert all(type(w) is int and 0 <= w < len(values) for w in wires)
                values.append((all if op == 'and' else any)(values[w] for w in wires))
            assert 0 <= circuit['out'] < len(values)
            assert values[circuit['out']] == bool(rows[r] & 1 << c), (r, c)
    return len(circuit['gates'])


def groups_for_six(rows):
    groups = {}
    for i, r in enumerate(rows):
        groups.setdefault(r, []).append(i)
    parts = list(groups.values())
    if len(parts) > 6:
        raise ValueError('more than six distinct profiles')
    while len(parts) < 6:
        bucket = next(p for p in parts if len(p) > 1)
        parts.append([bucket.pop()])
    return parts


def six_context(rows, side):
    groups = groups_for_six(rows)
    g = Circuit()
    labels = [g.union(side + k for k in part) for part in groups]
    masks = [sum(((rows[p[0]] >> j) & 1) << i for i, p in enumerate(groups)) for j in range(8)]
    return g, labels, masks


def output(g, masks, lookup, side):
    terms = []
    for j, mask in enumerate(masks):
        if mask == 0:
            continue
        col = 8 - side + j
        terms.append(col if mask == 63 else g.gate('and', col, lookup[mask]))
    return g.finish(g.union(terms))


def split_six(rows, side, half):
    g, labels, masks = six_context(rows, side)
    wire = {1 << i: w for i, w in enumerate(labels)}
    used = sorted(set(masks) - {0, 63})
    for block in (half, 63 ^ half):
        need = {mask & block for mask in used}
        useful_pairs = sorted(x for x in need if x.bit_count() == 2)
        if block in need and not useful_pairs:
            useful_pairs.append(sum(1 << i for i in indices(block)[:2]))
        for pair in useful_pairs:
            wire[pair] = g.union(labels[i] for i in indices(pair))
        if block in need:
            pair = useful_pairs[0]
            wire[block] = g.union([wire[pair], wire[block ^ pair]])
    for mask in used:
        a, b = mask & half, mask & (63 ^ half)
        if a and b:
            wire[mask] = g.union([wire[a], wire[b]])
    return output(g, masks, wire, side)


def matchings(xs):
    if not xs:
        yield []
    else:
        a = xs[0]
        for i, b in enumerate(xs[1:], 1):
            for tail in matchings(xs[1:i] + xs[i+1:]):
                yield [(a, b)] + tail


def paired_dense(rows, side, pairs):
    g, labels, masks = six_context(rows, side)
    blocks = [(1 << a) | (1 << b) for a, b in pairs]
    wire = {1 << i: w for i, w in enumerate(labels)}
    for block in blocks:
        wire[block] = g.union(labels[i] for i in indices(block))
    for a, b in combinations(blocks, 2):
        wire[a | b] = g.union([wire[a], wire[b]])
    for missing in range(6):
        block = next(b for b in blocks if b & (1 << missing))
        wire[63 ^ (1 << missing)] = g.union([wire[63 ^ block], wire[block ^ (1 << missing)]])
    for mask in sorted(set(masks)):
        if mask in wire:
            continue
        missing = indices(63 ^ mask)
        assert len(missing) == 2
        # Two independent options: intersect two leave-one-out masks, or
        # take the surviving full pair plus the two surviving singletons.
        if sum(m.bit_count() == 5 for m in set(masks)) >= 5:
            wire[mask] = g.gate('and', *(wire[63 ^ (1 << i)] for i in missing))
        else:
            whole = next(b for b in blocks if b & mask == b)
            wire[mask] = g.union([wire[whole]] + [labels[i] for i in indices(mask ^ whole)])
    return output(g, masks, wire, side)


def clique_dense(rows, side):
    g, labels, masks = six_context(rows, side)
    missing = {63 ^ m for m in masks}
    isolated = sorted(m for m in missing if m.bit_count() == 1)
    if len(isolated) != 2:
        return None
    a, b = isolated
    four = [1 << i for i in indices(63 ^ (a | b))]
    if missing != {a, b, *(u | v for u, v in combinations(four, 2))}:
        return None
    wire = {1 << i: w for i, w in enumerate(labels)}
    base = g.union([wire[a], wire[b]])
    all_four = g.union(wire[t] for t in four)
    for i, u in enumerate(four[:-1]):
        core = g.union([base, wire[u]])
        for v in four[i+1:]:
            wire[a | b | u | v] = g.union([core, wire[v]])
    wire[63 ^ a] = g.union([all_four, wire[b]])
    wire[63 ^ b] = g.union([all_four, wire[a]])
    return output(g, masks, wire, side)


def solve_six(rows):
    if len(rows) != 8 or any(type(x) is not int or not 0 <= x <= 255 for x in rows):
        raise ValueError('expected eight integer row masks in 0..255')
    for side, profiles in [(0, rows), (8, transpose(rows))]:
        if len(set(profiles)) > 6:
            continue
        candidates = []
        for half in range(1, 64, 2):
            if half.bit_count() == 3:
                candidates.append(split_six(profiles, side, half))
        best = min(candidates, key=lambda c: len(c['gates']))
        if len(best['gates']) > 32:
            for pairs in matchings(list(range(6))):
                candidates.append(paired_dense(profiles, side, pairs))
            exceptional = clique_dense(profiles, side)
            if exceptional:
                candidates.append(exceptional)
            best = min(candidates, key=lambda c: len(c['gates']))
        assert check(rows, best) <= 32
        return best
    raise ValueError('the six-profile theorem does not cover this table')


def rows_from_masks(masks):
    """Eight physical rows; labels 0 and 1 appear twice."""
    logical = [sum(((m >> i) & 1) << j for j, m in enumerate(masks)) for i in range(6)]
    return tuple(logical + logical[:2])


def lean_file(rows, c, name):
    if not name.isascii() or not name.isalnum() or not name[0].isalpha():
        raise ValueError('use an alphanumeric Lean declaration name')
    def seq(xs):
        return '[' + ','.join(map(str, xs)) + ']'
    gates = ',\n  '.join('⟨.' + op + ',' + seq(ws) + '⟩' for op, ws in c['gates'])
    cases = ' | '.join(['rfl'] * len(c['gates']))
    mono = ('rcases hg with ' + cases + ' <;> simp') if cases else 'exact False.elim hg'
    return f'''import PEqualNP.Defs.Represents

namespace OpenGoatSprint.{name}
open PEqualNP.CircuitLowerBounds

def rows : List Nat := {seq(rows)}
def table (r c : Fin 8) : Bool := (rows.getD r.val 0).testBit c.val
def gates : List Gate := [
  {gates}]
def circuit : Circuit := ⟨gates,{c['out']}⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem certificate : PEqualNP.Represents.RepSizeAtMost table {len(c['gates'])} := by
  refine ⟨circuit, ?_, by decide, by decide⟩
  intro gate hg
  simp only [circuit, gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  {mono}

end OpenGoatSprint.{name}
'''


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('rows', nargs=8, help='hexadecimal row masks, bit 0 = column 0')
    p.add_argument('--lean', type=Path)
    args = p.parse_args()
    row_masks = [int(v, 16) for v in args.rows]
    cert = solve_six(row_masks)
    print(json.dumps(cert))
    if args.lean:
        args.lean.write_text(lean_file(row_masks, cert, 'Example'))
