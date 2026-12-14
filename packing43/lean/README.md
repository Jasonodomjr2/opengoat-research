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
```

[Local output](check.txt) records the axiom checks. They report only propext, Classical.choice and Quot.sound. We ran Lean directly against the same prebuilt mathlib revision. This proof does not decide whether 33 blocks exist.
