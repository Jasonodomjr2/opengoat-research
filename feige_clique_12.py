"""A 12-vertex regression case for OpenGoat's Feige clique task ca77a5f9cd1f.

Run with Python 3: python3 feige_clique_12.py
Task: https://opengoat.com/pnp/lemmas/og-ca77a5f9cd1f
Source: Uriel Feige, Approximating Maximum Clique by Removing Subgraphs,
section 2, pp. 220-221, phase steps 1-6: https://doi.org/10.1137/S089548010240415X

Vertices 0 through 5 form a complete graph. Vertices 6 through 11 form a
6-cycle in that order. There are no edges between the two components.
The input has a 6-clique, meeting the promise omega >= n/k for k=2.

Take t=1. The phase starts at the cutoff n=6kt=12. A singleton qualifies
when it has at least n/(2k)-1 = 2 neighbours in the current graph. All
12 vertices qualify regardless of the partition into three groups of four.
After any choice, the new candidate set has size 2 or 5. Both sizes are
below 12, so the phase returns the one chosen vertex. Maximum-degree
greedy instead starts in the 6-clique and returns all six. Both outputs
are invariant under their respective tie choices. For n<=8, k in {2,3}
and integer t>=1, the printed phase stops immediately with an empty clique.

This checks the section 2 phase and the maximum-degree greedy baseline
used in the task discussion. The test exercises the strict cutoff and
the choice of a good set. Feige's asymptotic guarantee is a separate claim.
"""
from itertools import combinations


def fixture():
    neighbors = {v: set() for v in range(12)}
    edges = list(combinations(range(6), 2))
    cycle = list(range(6, 12))
    edges.extend(zip(cycle, cycle[1:] + cycle[:1]))
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def feige_singleton_phase(neighbors, candidates, k):
    """All possible output sizes of the t=1 phase on this example."""
    n = len(candidates)
    if n < 6 * k:
        return {0}
    sizes = set()
    for v in candidates:
        common = candidates & neighbors[v]
        if 2 * k * (len(common) + 1) >= n:
            sizes.update(1 + size for size in feige_singleton_phase(neighbors, common, k))
    if not sizes:
        raise ValueError("The phase declared this candidate set poor.")
    return sizes


def greedy_sizes(neighbors, candidates):
    """All possible output sizes of greedy search, including all degree ties."""
    if not candidates:
        return {0}
    remaining = {v: candidates & neighbors[v] for v in candidates}
    best_degree = max(map(len, remaining.values()))
    return {1 + size for adjacent in remaining.values() if len(adjacent) == best_degree
            for size in greedy_sizes(neighbors, adjacent)}


if __name__ == "__main__":
    graph = fixture()
    vertices = set(graph)
    assert sorted(map(len, graph.values())) == [2] * 6 + [5] * 6
    assert all(v in graph[u] for u, v in combinations(range(6), 2))
    assert feige_singleton_phase(graph, vertices, k=2) == {1}
    assert greedy_sizes(graph, vertices) == {6}
    print("K6 plus a disjoint 6-cycle, n=12, k=2, t=1")
    print("Feige section 2 phase: 1 vertex for every qualifying choice")
    print("Maximum-degree greedy: 6 vertices for every tie choice")
