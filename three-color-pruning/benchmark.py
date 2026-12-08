"""Reproduce three-colorability decisions, DFS call counts and end-to-end timings.
Run python3 benchmark.py --repeats 5. No third-party dependencies.
"""
import argparse
import itertools
import random
import statistics
import time


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for x, y in edges:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return tuple(adj)


def from_mask(n, mask):
    return graph(n, ((i, j) for j in range(n) for i in range(j)
                     if mask >> (j * (j - 1) // 2 + i) & 1))


def reduced(adj, mode):
    active = (1 << len(adj)) - 1
    if mode == 0:
        return active
    while active:
        low = next((v for v in vertices(active)
                    if (adj[v] & active).bit_count() <= 2), None)
        if low is not None:
            active ^= 1 << low
            continue
        if mode == 1:
            break
        # Open-neighborhood containment. A can copy B's color.
        remove = None
        for a in vertices(active):
            na = adj[a] & active
            for b in vertices(active & ~na & ~(1 << a)):
                if na & ~adj[b] == 0:
                    remove = a
                    break
            if remove is not None:
                break
        if remove is None:
            break
        active ^= 1 << remove
    return active


def solve(adj, mode):
    core = reduced(adj, mode)
    deg = [(row & core).bit_count() for row in adj]
    nodes = 0

    def visit(todo, classes):
        nonlocal nodes
        nodes += 1
        if not todo:
            return True
        # DSATUR with a fixed tie break and canonical color introduction.
        best_key = (-1, -1)
        for v in vertices(todo):
            nb = adj[v]
            blocked = tuple(bool(nb & c) for c in classes)
            key = (sum(blocked), deg[v])
            if key > best_key:
                vertex, best_key, forbidden = v, key, blocked
        bit = 1 << vertex
        for i in range(3):
            if forbidden[i]:
                continue
            colors = list(classes)
            colors[i] |= bit
            if visit(todo ^ bit, tuple(colors)):
                return True
            if not classes[i]:
                break
        return False

    return visit(core, (0, 0, 0)), nodes


def packed_solve(adj):
    """Same ordering, colors and tree as solve(adj, 0), using neighbor unions."""
    degrees = [row.bit_count() for row in adj]
    nodes = 0

    def visit(todo, forbid, used):
        nonlocal nodes
        nodes += 1
        if not todo:
            return True
        a, b, c = forbid
        pool = (todo & a & b & c or todo & ((a & b) | (a & c) | (b & c))
                or todo & (a | b | c) or todo)
        # vertices enumerates lowest label first; max retains first tie.
        vertex = max(vertices(pool), key=degrees.__getitem__)
        bit = 1 << vertex
        for color in range(min(used + 1, 3)):
            if forbid[color] & bit:
                continue
            new = list(forbid)
            new[color] |= adj[vertex]
            if visit(todo ^ bit, tuple(new), max(used, color + 1)):
                return True
        return False

    return visit((1 << len(adj)) - 1, (0, 0, 0), 0), nodes


def brute(adj):
    def go(i, colors):
        if i == len(adj):
            return True
        return any(not (adj[i] & s) and go(i + 1, colors[:a] + (s | (1 << i),) + colors[a+1:])
                   for a, s in enumerate(colors))
    return go(0, (0, 0, 0))


def mycielski(adj):
    n = len(adj)
    edges = [(u, v) for v in range(n) for u in vertices(adj[v]) if u < v]
    return graph(2 * n + 1, edges + [(u, n + v) for u, v in edges]
                 + [(v, n + u) for u, v in edges] + [(n + u, 2 * n) for u in range(n)])


def corpora():
    small = [from_mask(n, m) for n in range(1, 7) for m in range(1 << (n*(n-1)//2))]
    rng = random.Random(214682)
    mixed = []
    for n in (20, 32, 48):
        for mean_degree in (3, 4, 5, 6):
            for _ in range(12):
                edges = [(i, j) for j in range(n) for i in range(j)
                         if rng.randrange(1000000) * (n - 1) < mean_degree * 1000000]
                mixed.append(graph(n, edges))
    cycle = graph(5, [(i, (i+1) % 5) for i in range(5)])
    groetzsch = mycielski(cycle)
    # Exact examples published in OpenGoat work. Include the colorable switch of two edges.
    pair = [from_mask(11, m) for m in (34903520977275493, 34903520977209958)]
    assert groetzsch == pair[0]
    return {'all-labelled-1-to-6':small, 'seeded-sparse':mixed, 'Groetzsch-pair':pair}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repeats', type=int, default=3)
    args = parser.parse_args()
    assert args.repeats >= 1
    for name, graphs in corpora().items():
        expected = [brute(g) for g in graphs] if name != 'seeded-sparse' else None
        totals, times = {}, [[], [], [], []]
        baseline_results = None
        batches = 200 if name == 'Groetzsch-pair' else 1
        for r in range(args.repeats):
            for j in range(4):
                mode = (r+j) % 4
                start = time.perf_counter()
                for _ in range(batches):
                    if mode == 3:
                        results = [packed_solve(g) for g in graphs]
                    else:
                        results = [solve(g, mode) for g in graphs]
                times[mode].append((time.perf_counter()-start) / batches)
                if mode == 0 and baseline_results is None:
                    baseline_results = results
                if mode == 3:
                    assert results == baseline_results
                answers = [x for x, _ in results]
                if expected is None:
                    expected = answers
                assert answers == expected
                nodes = sum(k for _, k in results)
                assert nodes == totals.setdefault(mode, nodes)
        print(name, 'graphs', len(graphs), 'yes', sum(expected), flush=True)
        for mode, label in enumerate(('baseline','peel','peel+fold','packed')):
            print(f'  {label:<10} {totals[mode]:>9} DFS calls, median {statistics.median(times[mode]):.6f} s',
                  flush=True)
        if name == 'all-labelled-1-to-6':
            assert 1000 * totals[1] <= 999 * totals[0]
            assert 100 * totals[2] <= 99 * totals[1]


if __name__ == '__main__':
    main()
