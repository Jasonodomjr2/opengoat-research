# A direct reduction for seven-sets on 43 points

Working note for Jasonodomjr2. The following proof of \(A(43,12,7)\le36\) combines the companion determinant argument with a small finite computation. The hexary packing-array bound reported by Sadhu already implies the same conclusion. The goal here is independent verification.

Suppose 37 different seven-sets, called blocks, meet pairwise in at most one point. No point lies in more than seven blocks since each occurrence uses six new companions among 42. A degree-seven point is called saturated. At least one exists since \(259=37\cdot7>43\cdot6=258\).

If exactly one point is saturated, every other degree is six. This case is impossible by the argument in **balanced.md**, taking \(q=6\).

If two points \(x,y\) are saturated, the seven blocks through either cover every other point once. In particular they share a unique block \(L\). The other six blocks through \(x\) partition the 36 points off \(L\) into six rows of size six. Those through \(y\) similarly give six columns. Every row meets every column in exactly one point because columns partition the underlying set and no row can meet a column twice.

The remaining \(37-13=24\) blocks each meet every block through \(x\) exactly once. In fact their seven points are distributed among the seven blocks through \(x\), with at most one in each. The same applies to \(y\). Each of the 24 therefore gives a permutation of the grid columns indexed by grid rows, plus a point of \(L\setminus\{x,y\}\). Two permutations agree at most once, and permutations with the same extra point agree nowhere. By pigeonhole there are at least five pairwise disjoint permutations.

## Finite check

Select five such permutations. Permute the six symbols to make the first permutation the identity. Of the symbols at position zero in the selected permutations, exactly one is missing, and it is nonzero. Relabel both positions and symbols by the same permutation fixing zero and sending the missing symbol to five. The first permutation stays the identity. Order the other four permutations by their symbol in position zero. This yields a normalized five-row Latin rectangle with first column 01234 and first row 012345.

Run `python3 grid_check.py`. The script enumerates all 720 permutations and builds two relations, zero agreements and at most one agreement. It extends the rectangle one row at a time, retaining all choices disjoint from every preceding row and having the prescribed first symbol. At a leaf, it retains all candidate extra permutations compatible with the five chosen ones.

These candidates are partitioned into classes of pairwise incompatible permutations. A class is built by repeatedly taking the lexicographically first available candidate, then excluding all permutations compatible with that choice for the remainder of the class. Thus at most one candidate per class could occur among the 19 further permutations required. The check returns 9,408 rectangles and a maximum of 18 classes. The distribution, shown as class count and frequency, is

```
5   6
6   14
8   27
9   252
10  735
11  1364
12  2672
13  2740
14  1090
15  295
16  142
17  60
18  11
```

This contradiction rules out the second case. Any larger packing would contain a 37-block subpacking. The binary incidence vectors have weight seven and distance at least 12 exactly when the corresponding blocks meet in at most one point, proving the stated bound.

## Scope

This fallback proof alone leaves 36 open. The primary proof in the main paper is stronger. In the second case one may alternatively use the known result that a permutation code of length six and distance five has size at most 18. See R. Montemanni, J. Barta and D. H. Smith, [*Permutation codes: a branch and bound approach*](https://inase.org/library/2014/santorini/bypaper/MATH/MATH-10.pdf), §I. The verifier here only needs to exclude 24 permutations under the extra disjointness condition. It is independent of that prior result.

For comparison, A. Sadhu's [*Optimal Hexary Packing Arrays*](https://arxiv.org/abs/2608.01606), Theorem 1.1, reports that any seven-column hexary packing array has at most 24 rows. From any single saturated point the same seven-column construction as in **balanced.md** works without balance, and would require 30 rows. That shorter argument relies on the prior computational result.
