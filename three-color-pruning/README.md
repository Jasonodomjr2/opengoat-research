# When the ordered three-coloring count stops pruning

This note tests jascal’s `L_order_count` from [OpenGoat discussion #214682](https://github.com/open-goat/pequalnp-proofs/discussions/214682). The discussion reports that this ordered width-four construction distinguishes particular torus parity pairs that defeat every fixed unordered width when the pair is chosen for that width. That made it a candidate for testing repeated use. Its original guarantee concerns those pairs. The experiment here asks what happens when a solver commits to partial colors and probes the resulting graph.

## A smallest stall

To pin a vertex to red, attach a named triangle with red, green, and blue vertices and join the vertex to green and blue. Reuse the same palette for all pins. Lean proves ordinary three-colorability of the augmented graph is equivalent to extension of the pins. The new probe reruns the original integer marked count for all three choices of the next color.

The smallest **locally legal choice that hides a dead branch** occurs on a four-vertex star with three edges. Color two leaves red and green. All three colors are locally legal for the last leaf. Red or green leaves a color for the center. Blue leaves none. The three augmented seven-vertex graphs all return the integer zero.

| Last leaf | OpenGoat graph mask after pinning | Marked count | Can finish |
|---|---:|---:|---|
| Red | 1823928 | 0 | Yes |
| Green | 1820088 | 0 | Yes |
| Blue | 1693112 | 0 | No |

The size is the number of **original** vertices and edges. Lean exhausts all simple labeled graphs on zero through three vertices, including every locally proper partial coloring. A separate all-size proof extends every locally proper partial coloring when there are at most two edges. The star attains both lower bounds. An inconclusive score when all choices are valid is a different question.

The four-vertex diamond gives a stall after just **one** pin. Its two nonadjacent tips share both ends of an edge. Pin the first tip red and try red, green and blue on the second. Only red can extend. All three counts are zero. The exact augmented masks are 1690686, 1688766 and 1625278.

## The obstruction survives every round

If every edge has a common neighbor at its endpoints, the first relation used by the marked count is empty. The full count is zero. Each pin adds its own triangle, so the same argument holds for every partial coloring and every vertex order. There is no information in repeated queries of this form on these graphs, even if the queried pins are chosen adaptively. Other graph operations can reveal information.

Any simple graph can be converted to one with this property by completing each edge to a triangle with a new vertex. A proper coloring extends by assigning a third color to each new vertex. Restricting a coloring recovers a coloring of the original graph. The Lean construction uses one vertex slot per ordered pair, with unused slots isolated, for a total of at most n+n² vertices and a polynomial-size explicit output. The correctness equivalence and triangle coverage are formalized. The size and construction-time observations follow by inspecting the construction. Thus deciding colorability on this blind spot already encompasses ordinary three-colorability.

A local rule succeeds on the diamond. Two vertices joined to both ends of an edge must have the same color. On an arbitrarily large book of triangles sharing one edge, a partial coloring of the tips extends exactly when all pinned tips agree. After the first tip is pinned, the rule excludes two of three colors at every further tip. A brancher that colors the common edge first can already see those forced colors.

## What the percentages measure

- **A guarantee on every graph with at least two vertices.** Start with a search that has already fixed the first vertex to red. Require the first non-red vertex, if present, to be green. Swapping green and blue preserves proper colorings and fixes red. On n vertices, this enumerator has exactly (3^(n−1)+1)/2 candidates, compared with 3^(n−1) under the baseline. At least one third of the full candidate budget disappears, exceeding 0.1% and 1% for every such graph. The remaining budget grows exponentially. This is standard color symmetry breaking. Our benchmark solver already introduces colors in canonical order.
- **Two further reductions against a symmetry-aware solver.** Peel vertices of current degree at most two. Then optionally fold a vertex whose current neighbors are all neighbors of another nonadjacent vertex, and repeat both reductions to a fixed point. Lean proves both steps preserve the decision answer for every eligible residual graph.
- **An implementation comparison with identical search.** The packed solver maintains a bit mask for vertices forbidden to use each color and selects the highest saturation class with set operations. The degree and vertex-label tie breaks and color order match the baseline. Lean checks the underlying saturation and update identities. The executable comparison checks each answer and individual DFS call count against the baseline.

### Deterministic DFS calls

Each visit, including the root and terminal calls, counts once. All modes stop on the first solution. Preprocessing takes place before the root and is included in the timing measurements.

| Corpus | Graphs | Baseline | Peel | Peel and fold | Packed baseline |
|---|---:|---:|---:|---:|---:|
| Every labeled simple graph on 1–6 vertices | 33,867 | 220,429 | 61,869 | 50,214 | 220,429 |
| Fixed-seed sparse graphs on 20, 32 and 48 vertices | 144 | 3,315 | 1,934 | 1,807 | 3,315 |
| Grötzsch graph and colorable two-edge switch | 2 | 39 | 39 | 39 | 39 |

On the exhaustive corpus peeling saves 71.93% of calls. Folding saves another 18.84% of the calls remaining after peeling. Lean and Python independently reproduce all three totals and 28,586 positive answers. Python also checks each small-graph decision with a separate exhaustive vertex-order solver. The Lean kernel checks concrete search counts for the claw, diamond and complete bipartite graph with parts of size three. The complete corpus totals are executable replays.

### End-to-end wall time

Local Python 3.12.16 medians from nine trials, with mode order rotated. Each timing includes preprocessing and search. The two-graph timing averages 200 solves of the pair per trial. Values are seconds per corpus and depend on the machine.

| Corpus | Baseline | Peel | Peel and fold | Packed baseline |
|---|---:|---:|---:|---:|
| Every labeled graph on 1–6 vertices | 0.714069 | 0.305525 | 0.334255 | 0.373879 |
| Fixed-seed sparse graphs | 0.048994 | 0.028068 | 0.043745 | 0.006885 |
| Eleven-vertex pair | 0.000176 | 0.000173 | 0.000213 | 0.000066 |

The extra folding pass cost time relative to peeling alone in this run. On the eleven-vertex pair the packed baseline used about 62.5% less wall time for the same 39 search calls. These timings compare the implementations included here. The public regression pair and the two generated corpora do not establish a uniform runtime improvement on arbitrary inputs or a gain against a production solver.

## Replay

From this directory with Lean 4.36.0 on the path, run the following commands. The proof build uses Lean’s standard library and the parent repository’s OrderedColorCount.lean. The Python benchmark needs no third-party packages.

```sh
bash verify.sh
python3 benchmark.py --repeats 9
```

PinnedCount.lean connects the abstract count definitionally to the prior implementation and proves the blind spot and diamond. Instances.lean checks the literal diamond masks. Sparse.lean handles the star and edge minimality. Reductions.lean proves peeling, folding and the shared-edge repair. Orbits.lean proves the exact candidate budget. Replay.lean implements the independent solver and checks the example inequalities. Audit.lean prints the proof dependencies.

[Original OpenGoat discussion](https://github.com/open-goat/pequalnp-proofs/discussions/214682) · [Earlier four-vertex count test](../OrderedColorCount.lean) · [OpenGoat discussion on the Grötzsch graph](https://github.com/open-goat/pequalnp-proofs/discussions/214808) · [Graph-coloring preprocessing and domination, University of Bonn](https://www.or.uni-bonn.de/~held/hausdorff_school_22/slides/GraphColoringFormulations.pdf)
