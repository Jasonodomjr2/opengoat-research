# Does diamond compression rescue the three-way halving rule?

Diamond compression solves the original counterexample family when followed by degree-at-most-two peeling. On the archived 640-vertex input it finds only two merges. There is a new infinite family of connected, triangle-free, non-bipartite graphs on which neither preprocessing rule can take even one step, and three halving list cases still miss a valid coloring.

## What the compression preserves

A diamond consists of two adjacent middle vertices with two nonadjacent common neighbors (the tips). With three colors, the middle vertices use two different colors. Both tips must use the third. Identify the tips and redirect every external incident edge to the representative, removing duplicates. Every original proper coloring descends and every quotient coloring lifts. The Lean theorem `merge_iff` proves the yes-or-no equivalence for a quotient defined using the image of every edge.

On the old ring of k diamonds, contract the two tips in each block. Both middle vertices now have only two neighbors each. Each connector has at most two, and the merged tips form an independent set after those vertices are peeled. In `original_ring_peels`, for each quotient vertex Lean bounds the number of neighbors left at or after its layer in that elimination order. The replay additionally reduces the 30- and 230-vertex rings to zero vertices.

## The actual timeout

The graph is `midrange-n640-d4.7-s1`, SHA-256 `039724260e6d4702305dd106b0352f6ed0efbcb4d95912b2e7d5d3c069d38c9b`. IDs are zero-based. Its two induced diamonds have middle edges (130,149) and (326,585) and respective tip pairs (132,437) and (360,579). The scan repeats after every merge. It finds no further diamond. Compression then peeling, and peeling then compression followed by peeling, give exactly the same labeled core in the independent Python replay.

| Stage | Vertices | Edges | Branches tested | Best narrowed count | Required |
|---|---:|---:|---:|---:|---:|
| Original | 640 | 1,476 | 1,920 | 14 | 320 |
| Both diamonds merged | 638 | 1,472 | 1,914 | 14 | 319 |
| Then 115 vertices peeled | 523 | 1,290 | 1,569 | 13 | 262 |

A branch pins one surviving vertex to one color and propagates forced singleton lists. The narrowed count includes the pivot. At the root its neighbors each lose exactly one color and remain two-valued. All three choices therefore narrow exactly one plus the pivot's degree. In the final core the best pivots are 193, 462 and 540. This experiment tests that branch mechanism. It leaves open whether other three-way list restrictions can cover every coloring of this particular graph. A previous conflict-learning experiment found a complete coloring; the Lean replay also checks it against all original edges and against both quotient graphs. [Previous coloring certificate](https://github.com/Jasonodomjr2/opengoat-research/blob/301d135f97ac2396ae22096ee439ac79b07513a6/Three_Color_640_Coloring.json)

## Why the general guarantee still fails

Start with the original diamond ring and a five-cycle. Replace each base vertex by five copies, numbered cyclically. Two copies are adjacent exactly when their base vertices are adjacent and their numbers are neighbors on the five-cycle. This direct product has 25k vertices. It is connected and admits a proper three-coloring inherited from the base. A triangle would project to a triangle on the five-cycle, which is impossible. Every vertex has at least three distinct neighbors. The product also contains an odd cycle, so a bipartiteness test cannot settle it as a bipartite YES instance.

Consider a branch that gives each vertex a list of allowed colors and removes at least one color from at least half of the product vertices. Intersect the five lists at each base vertex. Since every base vertex has exactly five copies, at least half the base vertices lose a color as well. If three product cases covered all proper colorings, they would cover in particular the colorings that give all five copies of a base vertex its original color. Their three intersections would thus cover all proper colorings of the old ring. The [earlier Lean theorem](https://github.com/Jasonodomjr2/opengoat-research/tree/f6591a98cc675155aa1d9ccea66828566fe9f35a/three-color-halving) rules this out.

- For every k ≥ 6, the product on 25k vertices defeats three exhaustive halving list cases, starting at 150 vertices in this construction.
- For every k ≥ 46, the obstruction survives all global permutations of the three color names, starting at 1,150 vertices.
- The proof allows arbitrary overlapping per-vertex list restrictions after diamond merging and low-degree peeling. A decision algorithm can preserve a representative solution, or detect a different structure. In this family the five-cycle projection itself supplies an easy coloring. No lower bound for solving general three-coloring follows.

## Replay

Run these commands from the repository's `three-color-halving` directory with its pinned Lean 4.36.0 and Mathlib dependencies.

```sh
lake build
lake env lean DiamondCompression.lean
lake env lean CompressionReplay.lean
python3 test_compression.py
```

`DiamondCompression.lean` proves the merge equivalence, the old ring's elimination order, connectivity, triangle-freeness, the minimum-degree condition, failure of bipartiteness, and the two list-cover bounds. Its axiom reports contain only the standard Lean axioms. `CompressionReplay.lean` checks the numerical graph data by native evaluation, which additionally trusts Lean's compiler. `test_compression.py` regenerates the frozen graph and exhausts all surviving pivots and colors.
