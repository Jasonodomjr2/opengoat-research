"""Kneser K(7,3) follow-up for OpenGoat task 55d27bff20c0.
https://opengoat.com/pnp/lemmas/og-55d27bff20c0

The 35 vertices are the triples on {0,...,6}, in lexicographic order.
Two triples are adjacent exactly when disjoint. For a prefix P in an order,
the frontier F contains the vertices of P adjacent to a vertex outside P.
The relation on F consists of the restrictions of all proper 3-colourings of
G[P]. The value in the task is the minimum over orders of the maximum,
over their prefixes, of the least determining arity of that relation.

Run "python3 kneser_7_3.py" for the exact size of the symmetry-reduced
subset search and the lower-bound certificate (standard library only).
Run "python3 kneser_7_3.py --check-order" to replay all 35 prefix arities
for an explicit order attaining maximum 8 (requires NumPy).

Symmetry. Each permutation of the seven ground elements preserves edges,
frontiers and colour extension. It therefore preserves prefix arity.
Adding a vertex commutes with the same permutation. The dynamic program
can store one state per orbit of subsets, with edges given by one-vertex
extensions of any representative. Every path through this quotient lifts
to an actual vertex order by relabeling each next edge to start at the
current representative. Burnside's lemma counts the orbits exactly.
A permutation fixes a subset iff that subset is a union of cycles of the
induced permutation on triples. The product of (1+x^cycle_length) counts
fixed subsets by size. Counting states does not measure solver runtime.

Lower bound. Every proper assignment on at most two vertices extends to
the entire graph. For distinct required colours choose a ground element x in
the first triple but not the second. For equal colours on intersecting triples
choose x in their intersection. Pick any y distinct from x. Give triples
containing x colour 0, other triples containing y colour 1, and the rest
colour 2. Two triples avoiding x and y cannot be disjoint. Relabel colours
as necessary.

In any order, consider the first prefix with any hidden vertex (a vertex of
the prefix outside the frontier). If a previously processed vertex u first
becomes hidden, it is adjacent to the newly added vertex w. Every other old
vertex becoming hidden at this step is also adjacent to w. There are no
triangles, so the other three neighbours of u are all on the frontier. If
only w is hidden, all four of its neighbours are on the frontier. In either
case there is a hidden u with at least three frontier neighbours. The
certificate below colours G-u with three such neighbours rainbow. It works
for any u and any choice of three of its neighbours by permuting the seven
ground elements: the neighbours are the four triples of the complement of u.
That frontier assignment cannot extend to u, although all its one- and
two-vertex restrictions extend. Hence every order reaches arity at least 3.

Scope. The checked interval is 3 <= value(K(7,3)) <= 8. Whether some
order keeps every prefix at arity 4 or less remains open in this check.
"""
import argparse
from itertools import combinations, permutations
from math import factorial

TRIPLES = tuple(combinations(range(7), 3))
N = len(TRIPLES)
EDGES = tuple((i, j) for i, j in combinations(range(N), 2)
              if set(TRIPLES[i]).isdisjoint(TRIPLES[j]))
ORDER = (0, 32, 33, 34, 31, 5, 1, 15, 22, 24, 23, 6, 20, 21, 28, 8, 19, 7,
         12, 4, 11, 27, 18, 13, 14, 30, 29, 25, 3, 2, 16, 26, 10, 9, 17)
PREFIX_ARITIES = (0, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5,
                  5, 5, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 0, 0, 0)


def subset_orbits():
    index = {triple: i for i, triple in enumerate(TRIPLES)}
    totals = [0] * (N + 1)
    for perm in permutations(range(7)):
        image = [index[tuple(sorted(perm[x] for x in t))] for t in TRIPLES]
        unvisited = set(range(N))
        fixed = [1] + [0] * N
        while unvisited:
            v = next(iter(unvisited))
            length = 0
            while v in unvisited:
                unvisited.remove(v)
                length += 1
                v = image[v]
            for size in range(N, length - 1, -1):
                fixed[size] += fixed[size - length]
        totals = [a + b for a, b in zip(totals, fixed)]
    group_size = factorial(7)
    assert all(count % group_size == 0 for count in totals)
    return [count // group_size for count in totals]


def check_rainbow_certificate():
    colors = "x0001000100000011212212112212110122"
    assert len(colors) == N and colors[0] == "x" and set(colors[1:]) == set("012")
    neighbors = [j for i, j in EDGES if i == 0]
    assert neighbors == [31, 32, 33, 34]
    assert {colors[v] for v in neighbors[:3]} == set("012")
    assert all(colors[u] != colors[v] for u, v in EDGES if u != 0)


def prefix_relations(np):
    neighbors = [set() for _ in range(N)]
    for u, v in EDGES:
        neighbors[u].add(v)
        neighbors[v].add(u)
    remaining = set(range(N))
    frontier = []
    relation = np.array(True)
    different_colors = ~np.eye(3, dtype=bool)
    for v in ORDER:
        remaining.remove(v)
        relation = np.repeat(relation[..., None], 3, axis=-1)
        for axis, u in enumerate(frontier):
            if u in neighbors[v]:
                shape = [1] * relation.ndim
                shape[axis] = shape[-1] = 3
                relation &= different_colors.reshape(shape)
        frontier.append(v)
        drop = tuple(i for i, u in enumerate(frontier) if not neighbors[u] & remaining)
        if drop:
            relation = relation.any(axis=drop)
            frontier = [u for i, u in enumerate(frontier) if i not in drop]
        yield tuple(frontier), relation


def exact_arity(np, relation):
    if relation.all() or not relation.any():
        return 0
    m = relation.ndim
    specified = (slice(3),) * m
    # A digit 0..2 specifies a colour. Digit 3 leaves it free.
    table = np.zeros((4,) * m, dtype=np.uint8)
    table[specified] = relation
    for j in range(m):
        axis = table.swapaxes(0, j)
        np.maximum(axis[0], axis[1], out=axis[3])
        np.maximum(axis[3], axis[2], out=axis[3])

    # An infeasible partial assignment is a witness of cost equal to its
    # number of pins. A feasible assignment can never witness failure.
    feasible = table.astype(bool)
    table.fill(m)
    for j in range(m):
        table.swapaxes(0, j)[3] -= 1
    table[feasible] = 255
    del feasible

    # Minimise over every way of freeing a subset of the pinned positions.
    for j in range(m):
        axis = table.swapaxes(0, j)
        for color in range(3):
            np.minimum(axis[color], axis[3], out=axis[color])
    return int(table[specified].max(where=~relation, initial=0))


def check_order():
    import numpy as np
    assert sorted(ORDER) == list(range(N))
    arities = []
    widths = []
    for frontier, relation in prefix_relations(np):
        widths.append(len(frontier))
        arities.append(exact_arity(np, relation))
    assert tuple(arities) == PREFIX_ARITIES and max(widths) == 13
    print("Prefix arities:", *arities)
    print("Maximum frontier:", max(widths), "Maximum arity on this order:", max(arities))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check-order", action="store_true")
    args = parser.parse_args()
    counts = subset_orbits()
    assert sum(counts) == 7013320 and max(counts) == 920446
    assert counts == counts[::-1]
    print("Labelled subsets:", 2 ** N, "Subset orbits:", sum(counts))
    print("Orbit counts by prefix size:", *counts)
    check_rainbow_certificate()
    print("Rainbow certificate checked. All-orders lower bound: 3.")
    if args.check_order:
        check_order()
