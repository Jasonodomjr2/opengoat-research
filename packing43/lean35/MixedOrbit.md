# Verifying the mixed grid reduction

Jasonodomjr2 with ChatGPT

The theorem `Packing43.Mixed.gridReduce` in `MixedOrbit.lean` reduces the exclusion of a `GridSeed D T` with five or six rows in `D` to seven `GridReject` statements. The statements concern 30,281 entries in finite arrays. The reduction establishes coverage. Its correctness does not require different entries to lie in distinct orbits. The proofs of the seven rejection statements are a separate step.

## Why seven arrays suffice

Use coordinates 0 through 5 on each axis of a square grid. Replace the cell at (0,0) by two exceptional points. The rows of `D` have pairwise disjoint charts and omit rare permutations. An ordinary permutation row therefore visits a nonzero column in grid row zero. These columns must differ, so there are at most five ordinary permutation rows. Every row of type 1 contains one particular exceptional point and every row of type 2 contains the other, giving at most one row of each type. See `MixedCaps.lean`.

A stage name records the counts of permutation rows, type 1 rows and type 2 rows, in that order. The table lists the numbers of stored representatives and of certificates for extending a representative in the preceding stage by one row.

| Stage | Preceding stage | Representatives | Extension certificates |
| --- | --- | ---: | ---: |
| 100 | 000 | 1 | 600 |
| 200 | 100 | 8 | 212 |
| 300 | 200 | 98 | 484 |
| 400 | 300 | 289 | 1,216 |
| 310 | 300 | 2,840 | 3,114 |
| 311 | 310 | 23,292 | 23,412 |
| 410 | 400 | 1,772 | 1,792 |
| 401 | 400 | 1,772 | 1,792 |
| 500 | 400 | 109 | 436 |
| 411 | 410 | 3,118 | 3,118 |
| 510 | 500 | 109 | 109 |
| 501 | 500 | 109 | 109 |

## How Lean checks coverage

Start from the empty family. Each extension certificate supplies a candidate row, a target family, and two permutations fixing zero. Lean checks both permutations and verifies that every row of the extended family maps into the target. Injectivity and the checked upper bound on the target's length imply equality of the families. For transposed rows, the two permutations exchange roles. The proof of `GridSeed.rename` transports all hypotheses, including the coloring and the bound on disjoint pairs.

Each candidate mask uses one bit per base-six word of length six. The theorem `candidateBits_ok` proves that all allowable disjoint extensions of the required type have their bit set. The check verifies that the proposed certificates cover every set bit. Thus a gap in the generated table cannot silently eliminate an extension. The proof of `advance` removes a row of the requested type, uses coverage of the smaller family, then transports the removed row through the verified extension.

The larger destination arrays use binary trees for faster lookup. The theorem `Tree.steps` checks coverage from the list of leaves and the validity of each returned target. Its proof does not assume correctness of any numerical cutoff used to navigate the tree.

## Recreating the Lean tables

The generated Lean files suffice for verification. For an independent regeneration, use a working copy containing `words.csv`, `pure/stages.cpp`, `pure/gbase.hpp`, and `MixedRebuild.py`. Run these commands from the directory containing `MixedRebuild.py`. The C++ generator writes `gridRows.txt` and `gridStages.txt` in `pure`.

```sh
(
  cd pure
  g++ -std=c++17 -O3 stages.cpp -o stages
  ./stages
)
python3 MixedRebuild.py pure regenerated
for f in regenerated/*.lean
do
  cmp "$f" "$(basename "$f")" || exit 1
done
```

The C++ and Python code produce candidate certificates. All acceptance tests in the generated Lean tables run with `decide +kernel`, and `MixedOrbit.lean` prints the axioms for the assembled reduction.

