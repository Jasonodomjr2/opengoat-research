"""Every vertex order of K(7,3) has frontier arity at least 7 at prefix 32.

OpenGoat ORDER-MIN-ARITY-KNESER, task b51b38433f4b. Python 3.10+,
standard library only. Run: python3 kneser_7_3_obstruction.py
Optional cross-check: add --exact with NumPy and kneser_7_3.py alongside.

Vertices are the triples on 0,...,6 in lexicographic order, numbered
0,...,34. Adjacent triples are disjoint. For each possible last-three
set S, take P = V - S and F = those vertices in P with a neighbor in S.
The frontier relation is the restriction of proper 3-colorings of G[P].

Each certificate specifies three omitted vertices and one coloring of F
in increasing vertex order. The entire coloring has no extension to P,
but every six-position restriction extends (possibly by a different
coloring). Thus no rule using just the six-coordinate projections
defines this relation. Every order has such a prefix. This decides the
threshold 4 question; it does not compute the exact optimal arity.
"""

import argparse
from collections import Counter
from itertools import combinations, permutations

VERTICES = tuple(combinations(range(7), 3))
POINT_SETS = tuple(frozenset(v) for v in VERTICES)
NEIGHBORS = tuple(
    frozenset(i for i, u in enumerate(POINT_SETS) if u.isdisjoint(v))
    for v in POINT_SETS
)
CERTIFICATES = {
    (0, 1, 2): "000010200",
    (0, 1, 5): "0000111220",
    (0, 1, 6): "0001100122",
    (0, 1, 12): "00001021201",
    (0, 1, 25): "00001101110",
    (0, 1, 28): "000011100",
    (0, 1, 34): "00011102",
    (0, 9, 14): "000002021111",
    (0, 9, 20): "011021000110",
    (0, 9, 24): "0000021111",
}


def signature(suffix):
    """Venn-region sizes classify triples of sets up to relabeling.

    Once the three sets are ordered, two configurations with the same
    eight region sizes are equivalent: match ground points separately
    in each region. Minimizing over the six orders forgets set order.
    """
    candidates = []
    for a, b, c in permutations(POINT_SETS[v] for v in suffix):
        sizes = [0] * 8
        for x in range(7):
            sizes[(x in a) + 2 * (x in b) + 4 * (x in c)] += 1
        candidates.append(tuple(sizes))
    return min(candidates)


def extends(prefix, pins):
    """Exact 3-colouring backtracking for G[prefix] with prescribed colours."""
    colors = dict(pins)
    if any(colors.get(w) == col for v, col in colors.items() for w in NEIGHBORS[v]):
        return False

    def search(uncolored):
        if not uncolored:
            return True
        best_vertex = None
        best_options = (0, 1, 2, 3)
        for v in sorted(uncolored):
            forbidden = {colors[w] for w in NEIGHBORS[v] if w in colors}
            options = tuple(c for c in range(3) if c not in forbidden)
            if not options:
                return False
            if len(options) < len(best_options):
                best_vertex, best_options = v, options
        rest = uncolored - {best_vertex}
        for color in best_options:
            colors[best_vertex] = color
            if search(rest):
                return True
        del colors[best_vertex]
        return False

    return search(prefix - colors.keys())


def check():
    universe = frozenset(range(len(VERTICES)))
    counts = Counter(signature(s) for s in combinations(sorted(universe), 3))
    certificates_by_type = {signature(s) for s in CERTIFICATES}
    if len(CERTIFICATES) != len(counts) or certificates_by_type != set(counts):
        raise ValueError("Certificates do not cover every suffix type exactly once")

    six_checks = 0
    for suffix, digits in CERTIFICATES.items():
        prefix = universe.difference(suffix)
        frontier = sorted(v for v in prefix if NEIGHBORS[v].intersection(suffix))
        if len(digits) != len(frontier) or set(digits) - set("012"):
            raise ValueError(f"Malformed certificate for {suffix}")
        pins = tuple(zip(frontier, map(int, digits)))
        if extends(prefix, pins):
            raise ValueError(f"Full certificate extends for {suffix}")
        for restriction in combinations(pins, 6):
            if not extends(prefix, restriction):
                raise ValueError(f"Six pins already fail for {suffix}: {restriction}")
            six_checks += 1
        print(f"suffix {suffix}, frontier {len(frontier)}, orbit {counts[signature(suffix)]}: OK")
    print(f"All {sum(counts.values())} last-three sets covered; "
          f"{six_checks} six-pin extensions verified.")
    print("Every order has arity at least 7 at its 32-vertex prefix.")


def check_exact():
    """Independent replay using Boolean elimination and the earlier arity checker."""
    import numpy as np
    import kneser_7_3 as original

    def conjunction(factors):
        scope = sorted(set().union(*(variables for variables, _ in factors)))
        table = np.ones((3,) * len(scope), dtype=bool)
        for variables, values in factors:
            shape = tuple(3 if v in variables else 1 for v in scope)
            table &= values.reshape(shape)
        return scope, table

    arities = []
    for suffix in CERTIFICATES:
        omitted = set(suffix)
        prefix = set(range(35)) - omitted
        frontier = {v for v in prefix if NEIGHBORS[v] & omitted}
        factors = [((a, b), ~np.eye(3, dtype=bool)) for a, b in original.EDGES
                   if a in prefix and b in prefix]
        factors.extend(((v,), np.ones(3, dtype=bool)) for v in prefix)
        hidden = prefix - frontier
        while hidden:
            def cost(x):
                touched = set().union(*(scope for scope, _ in factors if x in scope))
                return len(touched), x
            v = min(hidden, key=cost)
            scope, table = conjunction([f for f in factors if v in f[0]])
            factors = [f for f in factors if v not in f[0]]
            axis = scope.index(v)
            scope.pop(axis)
            factors.append((scope, table.any(axis=axis)))
            hidden.remove(v)
        scope, relation = conjunction(factors)
        if scope != sorted(frontier):
            raise ValueError("Unexpected frontier")
        arity = original.exact_arity(np, relation)
        arities.append(arity)
        print(f"{suffix}: exact prefix arity {arity}")
    if min(arities) != 7:
        raise ValueError("The exact replay disagrees with the certified minimum")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--exact", action="store_true", help="also use the original NumPy checker")
    args = parser.parse_args()
    check()
    if args.exact:
        check_exact()
