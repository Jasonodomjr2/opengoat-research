# Testing a three-way halving rule for exact three-coloring

A proposed shortcut would produce at most three cases. In each case at least half the vertices that still have all three colors would lose one or more colors. Collectively the cases would cover every proper coloring. This note tests that proposal at the root, where each vertex has all three colors. A single failing root suffices to rule out a rule required to work everywhere.

## The timed-out 640-vertex graph

We regenerated the labeled input `midrange-n640-d4.7-s1` from the frozen difficulty-ladder generator. Both solvers in that benchmark timed out on this input in all three five-second trials. Its adjacency SHA-256 is `039724260e6d4702305dd106b0352f6ed0efbcb4d95912b2e7d5d3c069d38c9b`, and it has 1,476 edges.

For each possible pivot, try each of its three colors, then propagate singleton lists until none remain to process. Here only the pivot becomes a singleton. Its neighbors each lose one color, so the number of narrowed vertices is exactly one plus its degree. The pivot itself counts toward the target. Each color gives the same count.

| Input | Pivot/color branches replayed | Target per branch | Best narrowed count | Best pivot IDs (zero-based) |
| --- | ---: | ---: | ---: | --- |
| All 640 vertices | 1,920 | 320 | 14 | 193 |
| Induced 3-core of 525 vertices | 1,575 | 263 | 13 | 193, 326, 462, 540 |

The 3-core comes from repeatedly removing a vertex with at most two remaining neighbors. Each such vertex can take a free color on restoration. For the core test the halving target is recomputed on the core alone. These measurements establish the failure of every single-pivot split with singleton propagation on this input. The existence of more general list covers on this particular graph is a separate question, as is its three-colorability.

## An infinite family defeats arbitrary list cases

Take a cyclic sequence of k diamonds. Each diamond is a four-vertex complete graph with one edge removed. The endpoints of that missing edge are its tips. Add one connector per diamond, adjacent to both tips of that diamond and both tips of the next. The graph has 5k vertices. For k at least six it is connected, every vertex has degree at least three, and low-degree peeling leaves it intact.

A list case gives each original vertex an allowed subset of the three colors. The lists may be picked anywhere, may overlap those in other cases, and may be computed with arbitrary knowledge of the graph. A case admits a proper coloring if the color at every vertex belongs to its list. A case halves the initial full lists if at least half of the vertices exclude at least one color.

* For every k ≥ 6, any collection of at most three halving list cases misses a proper coloring. The first size covered by this bound is 30 vertices. Smaller sizes are not claimed minimal.
* For every k ≥ 46, even three cases with arbitrary global color permutations miss a proper coloring. The first size covered by this stronger bound is 230 vertices.
* More generally, t cases fail whenever 8t < 3k + 8. All bounds allow the cases to depend on one another.

**Proof.** A diamond can rotate its three colors independently of every other diamond. Its tips have the same color. Once the diamonds are colored, each connector sees at most two distinct colors and can always be colored. For a halving case, count the vertices it could restrict using only the connectors and two chosen diamonds. On the 30-vertex ring those account for at most 6 + 8 = 14 vertices, short of the required 15. Thus we can assign a distinct diamond to each of three cases, find a forbidden color at one of its vertices, and rotate that diamond to use that color there. The three choices coexist in one proper coloring that all three cases reject. For larger k the same count applies. The general theorem repeats the argument once per case. Three cases under all six permutations produce at most 18 ordinary cases.

**Implication for a solver.** The obstruction applies to exhaustively covering colorings by per-vertex lists on the same graph. The diamonds themselves are easy to color. A decision solver may preserve one representative solution, replace a diamond with a smaller graph, or express relations among colors. These possibilities remain open. The theorem gives no running-time lower bound for general graph three-coloring.

## Verification

Use Lean 4.36.0 and the Mathlib revision pinned in the Lake configuration. From this directory, run the following.

```sh
lake exe cache get Mathlib.Data.Fintype.Perm Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Option Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Card Mathlib.Tactic.ByContra
lake build
python3 check_graph.py
```

`Halving.lean` contains the family theorems, the graph definition, and the proof of connectivity. The family proof uses standard Lean axioms. `Instance.lean` uses native evaluation for the numerical graph check and therefore additionally trusts Lean's compiler. It checks that the supplied adjacency is simple and undirected, that every deletion is legal, that the remaining graph has minimum degree at least three, and both maximum counts. The Python replay regenerates the graph, matches the SHA-256 and Lean data, and runs explicit queue-based propagation for all 3,495 pivot/color branches. To additionally match the status and graph fingerprint to the original benchmark, provide `--archive /path/to/Three_Color_Difficulty_Ladder.zip`.
