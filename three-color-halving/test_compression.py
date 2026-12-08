"""From three-color-halving run python3 test_compression.py to replay both inputs."""
from itertools import combinations
from collections import deque
from check_graph import NAME, graph


def diamonds(rows):
    """Enumerate both tips and the shared edge of an induced K4 minus one edge."""
    found = []
    for a, neighbors in rows.items():
        for b in neighbors:
            if b <= a:
                continue
            for u, v in combinations(sorted(neighbors & rows[b]), 2):
                if v not in rows[u]:
                    found.append((a, b, u, v))
    return sorted(found)


def merge(rows, u, v):
    for w in rows.pop(v):
        rows[w].remove(v)
        rows[w].add(u)
        rows[u].add(w)


def remove(rows, u):
    for w in rows.pop(u):
        rows[w].remove(u)


def compress(rows):
    rows = {v: set(ns) for v, ns in rows.items()}
    steps = []
    while True:
        found = diamonds(rows)
        if not found:
            return rows, steps
        a, b, u, v = found[0]
        merge(rows, u, v)
        steps.append((a, b, u, v))


def core(rows):
    rows = {v: set(ns) for v, ns in rows.items()}
    gone = []
    while True:
        small = next((v for v in sorted(rows) if len(rows[v]) <= 2), None)
        if small is None:
            return rows, gone
        remove(rows, small)
        gone.append(small)


def narrowed(rows, pivot, color):
    masks = dict.fromkeys(rows, 7)
    masks[pivot] = 1 << color
    queue = deque([pivot])
    while queue:
        u = queue.popleft()
        for v in rows[u]:
            before = masks[v]
            masks[v] &= ~masks[u]
            assert masks[v] != 0
            if before != masks[v] and masks[v].bit_count() == 1:
                queue.append(v)
    return sum(m != 7 for m in masks.values())


def report(rows, name):
    scores = [(narrowed(rows, v, c), v) for v in rows for c in range(3)]
    best = max(s for s, _ in scores)
    print(name, 'vertices', len(rows), 'edges', sum(map(len, rows.values())) // 2,
          'branches', len(scores), 'best', best, 'target', (len(rows)+1)//2,
          'pivots', sorted({v for s, v in scores if s == best}))


def ring(k):
    rows = {i: set() for i in range(5*k)}
    def edge(u, v):
        rows[u].add(v)
        rows[v].add(u)
    for i in range(k):
        start = 5*i
        for a,b in [(0,2),(0,3),(1,2),(1,3),(2,3),(4,0),(4,1)]:
            edge(start+a,start+b)
        for tip in (0,1):
            edge(start+4, 5*((i+1)%k)+tip)
    return rows


def main():
    raw = dict(enumerate(graph()))
    merged, steps = compress(raw)
    peeled, gone = core(merged)
    rawcore, _ = core(raw)
    reversed_order, more = compress(rawcore)
    reversed_order, _ = core(reversed_order)
    print(NAME, 'all initial diamonds', diamonds(raw), 'merge trace', steps)
    print('additional peeled:',len(gone),'peel-first merge trace:',more)
    assert reversed_order == peeled
    assert not diamonds(peeled)
    report(merged, 'after merges')
    report(peeled, 'final core')
    for k in (6,46):
        g = ring(k)
        reduced, d = compress(g)
        left, removed = core(reduced)
        print('original ring', k, 'blocks:',len(d),'merges,',len(removed),'peeled,',len(left),'left')
        assert not left


if __name__ == '__main__':
    main()
