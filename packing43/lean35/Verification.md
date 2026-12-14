# Two finite exclusions for the packing on 43 points

Jasonodomjr2 with ChatGPT

These lemmas concern the upper bound in the case of 33 blocks. Each lemma needs a separate structural argument connecting its hypotheses to the packing. The quoted counts describe the generated certificates. The Lean proofs use only the checked properties of the trees, without assuming the counts or the correctness of the generators.

## Permutation rows

A row consists of a label in a set of size five and a permutation of six symbols. Two distinct rows agree in at most one position including the label. A pair is missed when it agrees nowhere. The function _price_ counts each missed pair twice.

**Exclusion.** There is no such set of 15 rows with at most six missed pairs or of 16 rows with at most eight missed pairs. The Lean statement is `Packing43.Sparse.noPure` in `PureFinal.lean`.

Choose a label class D of size k, and write c for the number of missed pairs from D to other labels. For 15 rows, summing the negation of 5k > 10 + 2c over the five labels would give 75 ≤ 74. So some label satisfies the strict inequality. As k ≤ 6, the resulting bounds on c for k = 3, 4, 5, 6 are 2, 4, 6, 6 respectively. For 16 rows, a row with two or more misses may be removed, reducing to the previous case. Otherwise select a label class of size at least four. Each row misses at most once, so c ≤ k.

The permutations in D have pairwise zero overlap. Up to relabeling positions and symbols, the checked representative lists have sizes 16, 56, 40 and 22 for k = 3 through 6. The 15-row search uses all four lists. The 16-row search starts with k = 4.

For a remaining candidate w let f(w) count the permutations of D that agree nowhere with w. For any choice of r further candidates and any integer t ≥ 0, the sum of f over those r candidates is at least

$$
rt-\sum_{j=0}^{t-1}\#\{w\text{ available}\mid f(w)\le j\}.
$$

This follows by giving each selected candidate a cost t and deducting its shortfall once per threshold above its actual cost. Each count may be capped by an upper bound on the number selected. The same estimate is used in both searches.

Another lower bound comes from a triple of selected rows a, b, c. Suppose a has zero overlap with both b and c, but b and c overlap. Then b and c have different labels, so at least one of the pairs ab and ac is missed. The kernel checks that no pair is charged in two triples. The centers of the triples may repeat. This gives a lower bound on misses internal to the chosen rows, separate from the bound on pairs crossing into D.

| Rows | Size of D | Representatives | Binary splits | Charged triples |
|---:|---:|---:|---:|---:|
| 15 | 3 | 16 | 42,876 | 10,470 |
| 15 | 4 | 56 | 31,311 | 22,203 |
| 15 | 5 | 40 | 15,927 | 16,515 |
| 15 | 6 | 22 | 4,751 | 9,072 |
| 16 | 4 | 56 | 16,229 | 3,833 |
| 16 | 5 | 40 | 6,781 | 3,413 |
| 16 | 6 | 22 | 2,159 | 3,564 |
| **Total** | | **252** | **120,034** | **69,070** |

## A grid with one missing intersection

The second search uses both pencils of six blocks simultaneously. Their 35 intersections form a six-by-six grid with a gap at (0,0). Two additional points u and v replace the gap. In the search a row denotes a set of occupied points in this chart. Each ordinary row also has a label indicating which of four core points was omitted from the chart.

The 2,160 chart rows fall into three types of 720 each.

- Type 0 encodes a permutation of the grid columns. A permutation through the gap uses both u and v in place of that cell. Such a row is called rare and has no core label.
- Type 1 uses v and five cells, one per nonzero row index and in five distinct columns.
- Type 2 uses u and the transposed version of the type 1 condition.

**Exclusion.** There is no set of 18 chart rows satisfying all the following conditions. The Lean statement is `Packing43.Mixed.noMixed` in `GridFinal.lean`, with hypotheses defined in `GridSeed.lean`.

- Distinct chart rows share at most one point.
- A distinguished subset D consists of five or six pairwise disjoint ordinary rows.
- At most three disjoint pairs cross from D to its complement.
- The ordinary rows outside D admit a coloring by three colors in which intersecting rows receive different colors.

The last condition follows from the three remaining core points once the common label of D has been fixed. The search does not impose this condition on rare rows.

An ordinary row of type 0 uses one of five available cells in grid row zero. Thus at most five such rows may be in D. Type 1 rows all contain v, and type 2 rows all contain u, so each contributes at most one row to D. Independent permutations of the two axes fixing index zero reduce the seven possible type counts to the following lists.

| Counts of types 0, 1, 2 in D | Representatives | Binary splits | Coloring exclusions |
|:---:|---:|---:|---:|
| 5, 0, 0 | 109 | 11,530 | 157 |
| 4, 1, 0 | 1,772 | 23,299 | 323 |
| 4, 0, 1 | 1,772 | 23,194 | 322 |
| 3, 1, 1 | 23,292 | 135,826 | 318 |
| 5, 1, 0 | 109 | 15,196 | 1,306 |
| 5, 0, 1 | 109 | 15,216 | 1,304 |
| 4, 1, 1 | 3,118 | 22,748 | 430 |
| **Total** | **30,281** | **247,009** | **4,160** |

Here f(w) counts members of D disjoint from w. The last count in the threshold bound can be sharpened by specifying pairs of chart points. At most one selected row contains both points of any such pair. For q specified pairs, at most q selected rows can belong to their union of candidate sets. Only the remaining candidates need to be counted individually. The 219,616 leaves using this argument specify 886,573 point pairs in total.

The other leaves comprise 17,242 insufficient candidate counts, 36,272 direct threshold bounds and 4,160 failures of three-colorability. Of these coloring leaves, 2,616 use a clique of four. The color checker also handles larger witnesses by direct case analysis.

## Replaying the proofs

The generated Lean modules are sufficient for proof checking. The search programs only propose certificates. The permanent interfaces are the two exclusion theorems above.

- `PureChoose`, `PureReduce` and `PureStages` select and normalize the first label class. `PureProof` and `WedgeProof` justify the checks in the `PureChunk` modules.
- `MixedSeedBridge` produces the second search hypotheses. `MixedOrbit` verifies coverage under the coordinate changes. `GridProof`, `GridBandProof`, `GridPaintProof` and `MixedMasksProof` justify the checks in the `GridBatch` modules.
- The tree reductions use `decide +kernel`. To inspect dependencies, import the final modules and run

```lean
import PureFinal
import GridFinal

#print axioms Packing43.Sparse.noPure
#print axioms Packing43.Mixed.noMixed
```

In the local kernel check, both theorems depended only on `propext`, `Classical.choice` and `Quot.sound`. The final theorem `Packing43.A43` in `Exact43.lean` had the same three dependencies.

## Optional source regeneration

In this directory, `python3 pure/rebuild.py` writes the two sets of tree certificates into a temporary directory and compares all 162 generated Lean files against the distributed sources. It uses Python 3 and a GNU C++17 compiler. This check covers the trees and their batch statements. The independently verified grid orbit transitions have [their own generator](MixedOrbit.md).

The generator inputs are `words.csv`, `seeds.csv`, `tables.py`, `symtables.py` and the files under `pure/` listed in the script. The root directory for comparison is the parent of `pure/`. The script is optional for auditing the mathematical proof.
