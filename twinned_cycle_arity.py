"""OpenGoat ORDER-MIN-ARITY-FAMILY, task 55d27bff20c0.
Independent follow-up to theforkist and Jaysnotbad, December 9, 2026 (Boise).
Task: https://opengoat.com/pnp/lemmas/og-55d27bff20c0
Reproduce with Python 3.10+ and no packages: python3 twinned_cycle_arity.py

Exact values for all t >= 2: C5[t] = 4, C7[t] = C9[t] = 3 (values,
not graph identities). This supplies C5[4], C7[3,4], and C9[2,3,4].
The two earlier contributors had computed C5[2,3] and C7[2] and given
several upper bounds. This checker does not rely on their code or outputs.
The separate Kneser K(7,3) question is outside the scope of this result.

C_n[t] replaces each vertex of the cycle by t independent twins, joining
neighbouring blocks completely. At a prefix P, a frontier assignment must
extend to a proper colouring of the processed graph G[P]. Its arity is the
least k for which testing all restrictions of size at most k suffices.
The value is the minimum, over orders, of the maximum prefix arity.

Upper bound. All processed vertices in a block have the same frontier status.
Once their colours on the frontier are fixed, every hidden nonempty block
can use one colour: its vertices are independent and have the same neighbours.
Between frontier blocks, hidden blocks form paths (a component with no
frontier neighbour is always colourable). An equal-colour frontier edge
has a witness of size two. For one hidden block, failure means its adjacent
fixed blocks collectively use all three colours (three witnesses). For two
hidden blocks, the available colours at the two ends must admit a distinct
pair. Failure has a three-vertex witness if one end uses every colour, and
otherwise a four-vertex witness if both ends leave just the same colour.
For three or more hidden blocks, any pair of available end colours can be
joined: between two specified colours the loopless three-colour triangle
has walks of every length >= 2. Failure then has a three-vertex witness.
Missing endpoints impose no restriction. Thus four always suffices; three
suffices for orders with no two-block hidden component at any prefix.

For n=7,9 and t>=2, process one twin per block in cyclic order; finish blocks
in order 0,1,2,4,3,5,6,...,n-1. During the first sweep every processed vertex
is on the frontier. Afterwards every block is occupied, and a block is
hidden exactly when both neighbours are finished. The checker below tests
all completion masks on each indicated order. Inside a partially finished
block this mask is unchanged. Thus the upper bounds apply to all t>=2.

Lower bounds. Retain the first and last processed twin of each block in any
order for t>=2. At the prefix immediately after any retained vertex, each
block has the same occupied/finished status in the original and reduced
prefixes. Extend a frontier assignment by copying retained colours to deleted
twins in their block. It extends on the large prefix iff it extends on the
two-twin prefix: restriction gives one direction and copying a retained
processed twin in every occupied block gives the other. Thus any k-coordinate
obstruction on the large frontier pulls back to at most k coordinates on
the small one. Formally, if each <=k restriction of the small assignment
extends on the small prefix, its copied assignment passes every <=k test
on the large prefix. Consequently value(C_n[t]) >= value(C_n[2]).

The finite lower-bound certificates below rule out EVERY order at t=2.
For n=5 we compute actual relations and all ternary projections directly.
For n=7,9 we discard prefixes only with an exhibited obstruction to arity 2.
Within a layer twins are interchangeable, so prefix states are count vectors
with each entry 0,1,2. Testing all monotone paths through those vectors
covers every order. This is a mathematical argument plus executable finite
checks. There is no Lean formalization in this file.
"""
from functools import lru_cache
from itertools import combinations, product

COLORS = (1, 2, 4)


def frontier(counts):
    n = len(counts)
    return tuple(c if counts[i - 1] < 2 or counts[(i + 1) % n] < 2 else 0
                 for i, c in enumerate(counts))


def has_coloring(counts, pins):
    """Pinned block masks must be realized; unpinned blocks may be monochrome."""
    choices = []
    for count, pins_here in zip(counts, pins):
        if pins_here.bit_count() > count:
            return False
        choices.append((pins_here,) if pins_here else (COLORS if count else (0,)))
    for first in choices[0]:
        possible = {first}
        for allowed in choices[1:]:
            possible = {c for c in allowed if any(c & p == 0 for p in possible)}
        if any(c & first == 0 for c in possible):
            return True
    return False


def obstructs_two(counts):
    """A short list of sufficient ways a prefix can fail the binary test."""
    n = len(counts)
    f = frontier(counts)
    for left in range(n):
        for gap, mask_pairs in ((1, ((3, 4), (4, 3))), (2, ((3, 3),))):
            right = (left + gap + 1) % n
            if not all(counts[(left + d) % n] and not f[(left + d) % n]
                       for d in range(1, gap + 1)):
                continue
            for lm, rm in mask_pairs:
                pins = [0] * n
                pins[left], pins[right] = lm, rm
                if has_coloring(f, pins) and not has_coloring(counts, pins):
                    # Every proper pair on F extends even to the full graph:
                    # distinct blocks extend through paths in the 3-colour
                    # triangle (adjacent pins must differ); two different
                    # pins within one block force both neighbours to its
                    # third colour, and the remaining path has length >=2.
                    return True
    return False


def obstructs_three_direct(counts):
    """Direct vertex-colour enumeration for C5[2]; no hidden-path criterion."""
    n = len(counts)
    f = frontier(counts)
    vertices = [i for i, copies in enumerate(counts) for _ in range(copies)]
    boundary = [j for j, i in enumerate(vertices) if f[i]]
    if len(boundary) <= 3:
        return False
    previous_neighbors = [[k for k in range(j) if (i - vertices[k]) % n in (1, n-1)]
                          for j, i in enumerate(vertices)]
    relation = set()
    def visit(colors):
        j = len(colors)
        if j == len(vertices):
            relation.add(tuple(colors[k] for k in boundary))
            return
        forbidden = {colors[k] for k in previous_neighbors[j]}
        for color in range(3):
            if color not in forbidden:
                visit(colors + (color,))
    visit(())
    triples = list(combinations(range(len(boundary)), 3))
    projections = [{tuple(row[k] for k in tr) for row in relation} for tr in triples]
    for row in product(range(3), repeat=len(boundary)):
        if row not in relation and all(tuple(row[k] for k in tr) in image
                                       for tr, image in zip(triples, projections)):
            return True
    return False


def test_all_orders(n, bad_prefix):
    """True iff some complete block-count path avoids every certified bad prefix."""
    @lru_cache(None)
    def reachable(counts):
        if bad_prefix(counts):
            return False
        if all(c == 2 for c in counts):
            return True
        return any(reachable(counts[:i] + (v + 1,) + counts[i+1:])
                   for i, v in enumerate(counts) if v < 2)
    answer = reachable((0,) * n)
    return answer, reachable.cache_info().currsize


def check_order(n):
    order = (0, 1, 2, 4, 3, *range(5, n))
    finished = set()
    for step in (None, *order):
        if step is not None:
            finished.add(step)
        hidden = [((i - 1) % n in finished and (i + 1) % n in finished)
                  for i in range(n)]
        assert not any(not hidden[i-1] and hidden[i] and hidden[(i+1) % n]
                       and not hidden[(i+2) % n] for i in range(n))
    return order


if __name__ == '__main__':
    for n, threshold, predicate in [(5, 3, obstructs_three_direct),
                                    (7, 2, obstructs_two), (9, 2, obstructs_two)]:
        survives, states = test_all_orders(n, predicate)
        if survives:
            raise RuntimeError(f'Lower bound not certified for C{n}[2]')
        print(f'C{n}[2]: every order exceeds {threshold}; {states} prefix states visited.')
        if n > 5:
            print('Upper-bound finishing order:', check_order(n))
        print(f'C{n}[t], every t >= 2: exact value {threshold + 1}.')
