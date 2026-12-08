"""A heuristic for all 8x8 inputs. Only emitted circuits certify an upper bound."""
from collections import Counter
from itertools import combinations
from random import Random
from circuits import Circuit, check, transpose


def trial(rows, rng, side):
    graph = Circuit()
    terms = {mask: {j + 8 - side for j in range(8) if mask & (1 << j)}
             for mask in rows if mask not in (0, 255)}
    while True:
        pairs = Counter(pair for terms_row in terms.values()
                        for pair in combinations(sorted(terms_row), 2))
        shared = [(pair, n) for pair, n in pairs.items() if n > 1]
        if not shared:
            break
        # Slight variation in ordering can find sharing opportunities a greedy tie misses.
        best = max(n for pair, n in shared)
        if rng.randrange(5) == 0 and best > 2:
            best -= 1
        candidates = [pair for pair, n in shared if n >= best]
        a, b = rng.choice(candidates)
        w = graph.gate('or', a, b)
        for terms_row in terms.values():
            if a in terms_row and b in terms_row:
                terms_row.difference_update((a, b))
                terms_row.add(w)
    result = []
    for mask in dict.fromkeys(rows):
        if not mask:
            continue
        row_wire = graph.union(side + i for i in range(8) if rows[i] == mask)
        if mask == 255:
            result.append(row_wire)
        else:
            result.append(graph.gate('and', row_wire, graph.union(sorted(terms[mask]))))
    return graph.finish(graph.union(result))


def solve(rows, restarts=64, seed=20261207):
    rng = Random(seed)
    best = None
    for side, profiles in ((0, rows), (8, transpose(rows))):
        for _ in range(restarts):
            c = trial(profiles, rng, side)
            if best is None or len(c['gates']) < len(best['gates']):
                best = c
    check(rows, best)
    return best
