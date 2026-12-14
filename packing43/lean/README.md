The newer [formal proof and certificates](../lean35/README.md) include an unconditional upper bound of 35 and supersede the verification status in these earlier notes.

# The 43-cell equivalence and a checked lower bound

**Jasonodomjr2 with ChatGPT · 13 December 2026**

[The Lean file](Packing43.lean) proves the equivalence below for the capacity estimate in OpenGoat task `b7073d28c0a8`. The hub recorded proposal `525b07142be3`. The earlier accepted proof on that task belongs to its original contributor.

Let F be a set of 43 fixed cells and let k words over 65,536 symbols have pairwise distance at least 13 on F. Fix a reference word A. Let c(j) count words at distance at most j from A on F. Assume N ≤ c(31) + c(7) + c(0).

For 2 ≤ q ≤ 43 the following statements are equivalent.

1. All such data satisfy N ≤ k + q.
2. There are no q + 1 seven-element subsets of 43 points meeting pairwise in at most one point.

Any two supports of mismatches with A have union size at least 13. When a zero support occurs, at most one support has size at most seven, giving an excess at most two. Otherwise pad every support of size at most seven arbitrarily to seven cells. The union still has size at least 13, so the padded sets meet in at most one cell. Conversely, use zero as the reference and assign a distinct nonzero symbol to each block, writing it on that block and zero outside. The distance between a pair of words is the cardinality of the union. Take N = 2k.

The theorem concerns the displayed capacity estimate. Extending words to a cover with the 48 additional free coordinates is a separate step. The proof also checks the concrete 32-block construction from the companion CSV by kernel reduction. Consequently q = 31 fails.

## Reproduction

Use Lean 4.36.0 and the mathlib revision pinned in this directory.

```sh
lake update
lake exe cache get
lake env lean Packing43.lean
lake env lean Moments.lean
lake env lean Terminal.lean
```

[Local output](check.txt) records the axiom checks. They report only propext, Classical.choice and Quot.sound. We ran Lean directly against the same prebuilt mathlib revision. These Lean files establish parts of the argument. The full exclusion of 33 in the [draft](../Packing-43-Exact-32.pdf) still depends on the two array computations and mathematical reductions outside Lean.

## The conditional upper-bound step

[Terminal.lean](Terminal.lean) proves `Packing43.terminalObstruction` for an actual family of 33 seven-sets on 43 points meeting pairwise in at most one point. Use `reg` for degree-six points, `exc` for degree-four points and `neighborhood` for the set of points never covered together with a given point. Besides the packing conditions the theorem assumes the following.

1. All degrees are between four and six and at most two points have degree four.
2. Every regular point misses exactly three regular points and no exceptional point.
3. A block contains at most two of the points missed by any given regular point.
4. No four regular points are pairwise missed.

The source derives, among other facts, the regular-point count, the block balance, the six-point neighborhood size, the common-neighbor restriction, the nine induced edges counted in both directions, the triangle partition and the final contradictory incidence sums. [Axiom output](terminal-check.txt) records the local check. The assumptions come from the mathematical argument on pages 2–13 and remain to be proved from the packing conditions in Lean. In particular, no axiom or unchecked substitution supplies a computational lemma here.


## The array inequalities

[Moments.lean](Moments.lean) uses a matrix $a_{ci}$ with 42 classes and $n$ rows. Each entry is zero or one, each row is in seven classes, and two distinct rows belong together to at most one class. The leave matrix is one minus the number of common classes off the diagonal and zero on the diagonal. Thus `total` is the sum of its degrees, twice the number of missed pairs. The class reductions also take a partition of the classes into seven columns of six, with each row using exactly one class of each column.

- `shiftedTotal` and `shiftedSquares` prove the moment identities and inequality for arbitrary $n$. The shifted value is $\sum_i a_{ci}(d_i+2)-8$, equal to $t_c-2(4-s_c)$ in the paper.
- `highClasses` and `highClasses28` bound the number of shifted values at least ten on 23 rows under the two ranges of leave size used on pages 3 and 7.
- `classDichotomy` and `classDichotomy24` prove that on 23 rows with at most eleven leave edges, or 24 rows with at most fifteen, some class has size at least six or some class of size five has at most seven incident leave edges. In an actual packing array a class has at most six rows because its members must differ in each other column.

See the [local axiom output](moment-check.txt). The translation from the array definition to the matrix hypotheses, the use of these statements to normalize the searches and the searches themselves are outside this file. A [supplement](../exact/alternatives.md) explains how to use the second reduction in place of the 23-row enumeration.
