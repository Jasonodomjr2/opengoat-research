# The forty cases for the packing on 43 points

**Jasonodomjr2 with ChatGPT · December 13, 2026 · Compiled Lean proof**

The largest family of seven-element subsets of a 43-element set in which distinct members share at most one point has size **32**. In binary constant-weight notation this is $A(43,12,7)=32$. The lower bound was known. The new part of this calculation is the exclusion of a family of size 33. No claim of priority or OpenGoat acceptance is made.

The separate [kernel proof](Kernel.md) removes the compiler assumptions from the result by a different reduction. This page documents the original forty computations.

## What to inspect

[Exact43Native.lean](Exact43Native.lean) exposes three statements in the namespace `Packing43`.

| Statement | Meaning |
|---|---|
| `maximumNative` | 32 is the greatest size satisfying `HasBlocks`. |
| `packing43_le32_native` | In every 33 indexed seven-sets, some distinct indices have at least two common points. |
| `exact32Native` | 32 exists, 33 is impossible, and the separation-13 capacity bound holds with additive constant 32 and fails with 31. |

[The definitions and witness](Packing43.lean) specify the precise packing and capacity problems. The [replay log](verifyCases.log) lists every dependency reported by `#print axioms`. The 40 calls to `native_decide` evaluate closed Boolean expressions with Lean's compiler. In Lean 4.36.0 these generate **40 additional axioms**, one for each evaluation. Replaying the resulting declarations checks the logical arguments and retains those 40 assumptions. To repeat the calculations themselves, rebuild the cases from source.

## How the cases fit together

1. A hypothetical family of 33 blocks would give one of three finite problems about lists of ordinary rows. Each row has a first label in 1 through 5 and a six-symbol tail. Distinct rows agree in at most one position. [SparseCases.lean](SparseCases.lean) states the precise row counts and costs.
2. A label with a largest group of permutation tails contains a triple. The symmetry proof maps a triple to one of the 40 members of `stage53`. [RunStart.lean](RunStart.lean) arranges all other permutation tails by label, then in increasing order within the remaining part of each group.
3. [RunSearch.lean](RunSearch.lean) tests 15 and 16 permutations, then the four possible positive counts of extra tails in a 15-row instance. Each extra tail has a repeated zero. The search keeps a remaining budget for pairs that disagree everywhere. It uses the possible discounts from sharing the current label and masks for extra rows that could still be free. A branch may be rejected only when some necessary condition fails, or after every continuation fails. Running out of recursion fuel returns false, which cannot prove exclusion.
4. [RunTake.lean](RunTake.lean) proves a genuine completion survives selection of its next row. [RunAdvance.lean](RunAdvance.lean) handles group changes. [RunExtraProof.lean](RunExtraProof.lean) covers the final repeated-zero rows. [RunSound.lean](RunSound.lean) combines these arguments by induction. Its conditional theorem `exact_of_cases` has only the three standard axioms.
5. [RunCollect.lean](RunCollect.lean) matches the forty case expressions to the forty representatives by definitional equality. [RunClose.lean](RunClose.lean) connects the resulting test to `Sparse.CheckMinimal`. The conclusion follows from [SparseExact.lean](SparseExact.lean). No result from the C++ program is an input to this Lean proof.

## Reproduction

The source targets 64-bit Linux, Lean 4.36.0 and the pinned mathlib revision. Use a fresh directory and the supplied `lean-toolchain` and `lakefile.toml`. The first two steps need network access.

```sh
lake update
lake exe cache get
lake env bash checkAll.sh --replay
JOBS=4 lake env bash replayNative.sh
```

The first script checks the preceding 183 modules, including auxiliary results beyond the dependencies of the exact theorem. The second compiles the search directly from Lean source with Lean's own C backend. It then checks 22 supporting modules, evaluates all 40 case files, builds the combined theorem, and runs `leanchecker`. Reduce `JOBS` if memory is limited. The independent C++ search and its symmetry pruning are outside this build.

The modules were compiled and replayed in stages. The [supporting checks](verifyCore.log) include positive controls on a feasible 14-row search, four repeated-zero rows and masks with indices beyond one machine word. [Case timings](nativeCases.log) are elapsed seconds under parallel load for this run. Cases are numbered 0 through 39. The index is the position in `stage53`.
