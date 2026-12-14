# An unconditional upper bound of 34 for seven-sets on 43 points

**Jasonodomjr2 with ChatGPT · 13 December 2026**

[Bound34.lean](Bound34.lean) proves that 32 blocks can be constructed and 35 are impossible. Each block is a seven-element subset of a 43-point set, and distinct blocks share at most one point. The corresponding binary constant-weight code has distance at least 12. Thus the Lean result is

$$
32 \le A(43,12,7) \le 34.
$$

The endpoint 32 is a known construction. This directory includes a kernel proof of the upper bound 34 and a **conditional** proof of the proposed exact value 32. The upper bound 34 uses no external classification or search hypothesis. These are local results. They carry no claim of priority, external review or OpenGoat acceptance.

## Reproduce

Install the Lean toolchain using elan. Run these commands in this directory with network access for the initial dependency installation.

```sh
lake update
lake exe cache get
lake env bash check34.sh --replay
```

The script builds the files in [dependency order](order34.txt) and replays each module with `leanchecker` against its imports. Omit `--replay` to compile only. The proof certificates are part of the Lean sources. No solver, C++ executable or generator is needed. The pinned versions are Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. An obsolete spelling of an if-lemma in Thin.lean produces a nonfatal deprecation warning on this version.

## Statements worth inspecting

| Theorem in namespace `Packing43` | What it establishes |
|---|---|
| `exists32` | The actual 32 blocks satisfy all size and pair conditions. |
| `degreeSix` | In any hypothetical packing of 33, each point occurs in at most six blocks. |
| `packing43_le35` | Any 36 seven-sets on 43 points have two distinct indices sharing at least two points. The statement uses the filtered cardinality convention of the hub. |
| `interval32_35` | The bounds above and their implications for the specific separation-13 capacity inequality. |
| `packing43_le34` | Any 35 blocks violate the intersection rule. |
| `interval32_34` | The construction, the upper bound of 34, the associated capacity result, and failure at 31. |
| `profile34` | A family achieving 34 would have one of exactly two possible degree distributions. |
| `exact32_of_extension` | If the finite [extension statement](Extend.lean) `Normal.SearchB` holds, 33 is impossible and 32 is exact. |

The unconditional statements above have no unverified mathematical premises. The last theorem has a visible premise. A clean axiom report does not remove that premise. The original C++ results supply evidence for it. An independent Lean certificate for it would close the stated gap.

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
4. [By23.lean](By23.lean) shows that at 34 blocks the sum of the positive shortfalls from degree five is at most one. [Profile34.lean](Profile34.lean) counts the only two surviving degree distributions. These are necessary conditions. Existence at 34 remains unresolved in this formalization.

| Points of degree 4 | Points of degree 5 | Points of degree 6 |
|---:|---:|---:|
| 0 | 20 | 23 |
| 1 | 18 | 24 |

[By23.lean](By23.lean) also proves `upper33_of_search` conditional on the 23-row `Normal.SearchA` premise. This premise is absent from the upper bound of 34.

## What remains at 32

[Extend.lean](Extend.lean) defines the unresolved search entirely on a seven-by-six grid. It asks whether a normalized 21-row array with at most 12 missed pairs and at least ten outside permutation tails can gain another six blocks under the column, intersection and degree constraints in `Lift`. Its seven columns include one omitted group. See the [main computation](../exact/extension/README.md). The [secondary audit](../exact/audit/README.md) covers the version requiring eleven outside permutations. It does not certify the extra ten-permutation branch.

[Reduction.lean](Reduction.lean) assembles the structural contradiction. [DegreeSix.lean](DegreeSix.lean) replaces the paper's first search with the fully proved degree bound. It uses only the second search as a hypothesis for the exact result. A competing example can be tested against the 32-block witness or the two explicit fields of [HasBlocks](Packing43.lean).

[First build and replay](check.log) covers the original 43 modules through the upper bound of 35. The [additional replay](check34.log) covers the 36 new modules for the bound of 34 and the equality cases. The additional modules were compiled in stages and then replayed in dependency order against the first build. The older command `lake env bash check.sh --replay` checks only the original result.
