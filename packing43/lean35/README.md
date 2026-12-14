# Packing seven-sets on 43 points

**Jasonodomjr2 with ChatGPT · 13 December 2026**

**[The exact result](Exact43.lean) is $A(43,12,7)=32$.** [Build instructions and proof guide](Kernel.md) cover the 373 modules used by the theorem. The [axiom report](Exact43.log) lists only the three standard axioms. The [mixed grid](GridArgument.md) accounts for the decisive restriction in the new proof.

The separate [compiled proof of 32](Native.md) adds 40 case checks and the [exact theorem](Exact43Native.lean). Each case uses `native_decide`. All 40 computations have been run locally and the combined theorem has been replayed. No priority, external review or OpenGoat acceptance is claimed.

## Earlier kernel proof of the upper bound 34

The preceding 183 modules, including [Bound34.lean](Bound34.lean), establish $32 \le A(43,12,7) \le 34$ using standard Lean axioms alone. These modules also contain two conditional routes to 32. The compiled proof discharges the 40-case premise of the second route.
 
## Reproduce the earlier bound of 34 and related results

Install the Lean toolchain using elan. Run these commands in this directory with network access for the initial dependency installation.

```sh
lake update
lake exe cache get
lake env bash checkAll.sh --replay
```

The script builds the files in [dependency order](orderAll.txt) and replays each module with `leanchecker` against its imports. Omit `--replay` to compile only. The proof certificates are part of the Lean sources. No solver, C++ executable or generator is needed. The pinned versions are Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. An obsolete spelling of an if-lemma in Thin.lean produces a nonfatal deprecation warning on this version.

The full order has 183 modules. [Audit43.lean](Audit43.lean) imports the endpoints. [Sharp24.lean](Sharp24.lean) is checked separately at the end. The [audit log](audit.log) shows the types and axiom reports, followed by the incremental kernel replays. All modules passed local Lean compilation and replay in stages. The full script is provided for a fresh reproduction. For just the earlier 34 upper bound, use `lake env bash check34.sh --replay`.

## Statements worth inspecting

| Theorem in namespace `Packing43` | What it establishes |
|---|---|
| `exists32` | The actual 32 blocks satisfy all size and pair conditions. |
| `degreeSix` | In any hypothetical packing of 33, each point occurs in at most six blocks. |
| `packing43_le35` | Any 36 seven-sets on 43 points have two distinct indices sharing at least two points. The statement uses the filtered cardinality convention of the hub. |
| `interval32_35` | The bounds above and their implications for the specific separation-13 capacity inequality. |
| `packing43_le34` | Any 35 blocks violate the intersection rule. |
| `interval32_34` | The construction, the upper bound of 34, the associated capacity result, and failure at 31. |
| `profile34` | Preliminary reduction to two degree distributions, strengthened below. |
| `onlyProfile34` | The only surviving profile has 20 points of degree five and 23 of degree six. There are 16 disjoint block pairs. |
| `Words24.unorderedMisses` | At least 14 pairs disagree everywhere among 24 length-seven words over six symbols with pairwise agreement at most one. |
| `exact32_of_minimal` | Conditional on the 40 starting cases in `Sparse.CheckMinimal`, the maximum is 32. |
| `exact32_of_extension` | If the finite [extension statement](Extend.lean) `Normal.SearchB` holds, 33 is impossible and 32 is exact. |

The unconditional statements above have no unverified mathematical premises. The last two theorems each have a visible premise. A clean axiom report does not remove that premise. [Exact43Native.lean](Exact43Native.lean) discharges the first of these two premises using compiled evaluation.

## Why the degree bound matters

Suppose 33 blocks exist and a point occurs seven times. Removing this point leaves seven disjoint groups of six. The other 26 blocks each take one point from every group. Each becomes a seven-entry word over a six-symbol alphabet. Two words agree at most once. A double count bounds the number of pairs agreeing nowhere by 17.

1. [PA26.lean](PA26.lean) uses column sums and second moments to find either a class of six with another class of at least four in its column, or two classes of five in one column with at most twelve incident misses in total. A class is the set of rows sharing a specified entry in a specified column.
2. [Normalize.lean](Normalize.lean) and [Seeds.lean](Seeds.lean) move that column to the front. In each branch the two selected groups use ten rows. Sixteen tails of length six remain. The proof records which symbol may repeat and which agreement and cost constraints must hold.
3. [OrbitCover.lean](OrbitCover.lean) checks coverage under relabeling. There are 56 cases for six plus four and 793 for five plus five. [SixCover.lean](SixCover.lean) and [PriceFinal.lean](PriceFinal.lean) close these with certificates verified in the kernel. The first branch uses partitions into incompatible choices. The other uses bounds on how many misses the remaining choices must cost. The masks and certificates are data. Their soundness and coverage are proved inside Lean.
4. [Upgrade.lean](Upgrade.lean) turns the 33-block degree bound into a 36-block obstruction. In a hypothetical 36-block packing every point would have degree at most six, by restriction. The sum of the deficits from six is six. At least 37 points have full degree. A point with a positive deficit shares blocks with at most 30 of them. Averaging gives a full-degree point whose six missed neighbors have total deficit at least two.
5. Take that point and its six missed neighbors as a new block. It meets every old block. The sum of its seven point degrees is at most 40, so at most four of the 36 old blocks meet it more than once. Keep 32 compatible blocks including all six through the selected point. Adding the new block produces 33 with a point of degree seven, a contradiction.

## From 35 to 34

1. [Smaller.lean](Smaller.lean) assumes 35 blocks. Restricting to 33 bounds each point degree by six. Double counting leaves at most 15 disjoint block pairs. At least 30 points have degree six. Averaging over them gives a point whose six incident blocks account for at most five disjoint pairs.
2. Of the other 29 blocks, at least 24 meet all six incident blocks. The six groups of six points on those blocks, together with the six remaining points, give seven columns. Each retained block takes one point per column. If the six incident blocks account for $q$ disjoint pairs, there are at least $29-q$ rows and at most $15-q$ disjoint pairs left. Until only 24 rows remain, remove an endpoint of any disjoint pair when one exists. This gives 24 rows with at most ten disjoint pairs.
3. [Step24.lean](Step24.lean) combines the two normalized cases. [SixCover24.lean](SixCover24.lean) and [Price24Final.lean](Price24Final.lean) exclude them by proved finite certificates. [Bound34.lean](Bound34.lean) closes the contradiction.
4. [By23.lean](By23.lean) shows that at 34 blocks the sum of the positive shortfalls from degree five is at most one. [Profile34.lean](Profile34.lean) first reduces the problem to two degree distributions. The second is ruled out below. The exact result now rules out both profiles.

| Points of degree 4 | Points of degree 5 | Points of degree 6 |
|---:|---:|---:|
| 0 | 20 | 23 |
| 1 | 18 | 24 |

[By23.lean](By23.lean) also proves `upper33_of_search` conditional on the 23-row `Normal.SearchA` premise. This premise is absent from the upper bound of 34.

## Stronger array result and the sole remaining profile

[Bound13.lean](Bound13.lean) excludes even 13 disjoint pairs in the 24-row projection. [Array13.lean](Array13.lean) removes the size requirement on every unselected row. [Words24.lean](Words24.lean) then proves a statement about arbitrary words, with no packing assumption. The ordered count is even by swapping the two indices. The lower bound of 28 ordered misses gives 14 unordered misses. [Sharp24.lean](Sharp24.lean) checks the first explicit example from [arrays24/all.out](../arrays24/all.out) against every pair. The lower bound is attained, so the minimum is exactly 14. This does not settle uniqueness.

In a hypothetical 34-block family let $g_i$ count blocks disjoint from block $i$. A regular point occurs six times. At most 23 of the 28 blocks off its pencil can meet all six pencil blocks. [Pool13.lean](Pool13.lean) proves that the six pencil blocks consequently have at least five disjoint incidences between them and the outside blocks.

[NoMatching.lean](NoMatching.lean) excludes the possibility that every block is disjoint from at most one other. Its geometric argument constructs six disjoint groups of six points in the uncovered-pair graph. The remaining six points other than the exceptional point give the last column. A 24-row subset would have at most twelve disjoint pairs.

[Penalty34.lean](Penalty34.lean) bounds the number of blocks with $g_i$ at least two. In the profile with a point of degree four, [ZeroEight.lean](ZeroEight.lean) forces eight blocks meeting all other blocks and a degree-five point on at least four such blocks. [NoEight.lean](NoEight.lean) contradicts the required incidence counts. [OnlyProfile.lean](OnlyProfile.lean) combines the results. The remaining profile has 20 points of degree five and 23 of degree six, with $\sum_i g_i=32$. From one to six blocks have $g_i\ge 2$ and every $g_i\le 4$.

## Reduction to 40 cases

[SparseExact.lean](SparseExact.lean) combines the proved degree and array bounds with [WeakSummary.lean](WeakSummary.lean). It requires just [Sparse.CheckMinimal](SparseDominance.lean). This is a finite obstruction concerning 15 or 16 ordinary rows with six-symbol tails and one of five first symbols. The geometry and the symmetry reduction to 40 triples are proved. [SparseOrder.lean](SparseOrder.lean) and [SparseCost.lean](SparseCost.lean) prove ordering and pruning facts used by the Lean verifier.

The [C++ run](../sparse/Sparse.txt) found zero accepted selections in each of the three tests. A smaller control returned 18. The [coverage audit](../sparse/SparseCoverage.txt) checked the 40 triples against the Lean tables and all 16,410,601 ordered agreement counts. This does not certify the recursive search. [RunSound.lean](RunSound.lean) proves the soundness of a separate Lean procedure for this purpose. [Reproduction and search details](../sparse/Sparse.md) describe the constraints and shared code.

## Earlier extension route to 32

[Extend.lean](Extend.lean) defines the unresolved search entirely on a seven-by-six grid. It asks whether a normalized 21-row array with at most 12 missed pairs and at least ten outside permutation tails can gain another six blocks under the column, intersection and degree constraints in `Lift`. Its seven columns include one omitted group. See the [main computation](../exact/extension/README.md). The [secondary audit](../exact/audit/README.md) covers the version requiring eleven outside permutations. It does not certify the extra ten-permutation branch.

[Reduction.lean](Reduction.lean) assembles the structural contradiction. [DegreeSix.lean](DegreeSix.lean) replaces the paper's first search with the fully proved degree bound. It uses only the second search as a hypothesis for the exact result. A competing example can be tested against the 32-block witness or the two explicit fields of [HasBlocks](Packing43.lean).

[First build and replay](check.log) covers the original 43 modules through the upper bound of 35. The [additional replay](check34.log) covers the 36 new modules for the bound of 34 and the equality cases. The additional modules were compiled in stages and then replayed in dependency order against the first build. The older command `lake env bash check.sh --replay` checks only the original result.

In this revision eight declarations in Five.lean were made public for use by FiveNew.lean. Their statements and proofs are unchanged. The additional checks include replay of the updated module.
