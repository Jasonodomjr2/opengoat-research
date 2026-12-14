# Linear packings of seven-sets on 43 points

**Project direction by Jason Odom (Jasonodomjr2) · 13 December 2026 · For independent review**

Jason directed the investigation and requested formal verification. OpenAI’s ChatGPT developed the proof arguments, wrote the search programs and Lean code, ran the local checks and drafted the report. Jason does not claim to have personally derived or independently verified the proof. See [AI disclosure, prior work and credits for all three results](../PACKING.md).

**The maximum is 32.** The [exact Lean proof](lean35/Exact43.lean) establishes $A(43,12,7)=32$ using only the standard axioms of Lean. It checks the 32-block example and rules out every family of 33. [Start here to reproduce it](lean35/Kernel.md) or inspect the [theorem types and axiom report](lean35/Exact43.log).

A separate [40-case proof](lean35/Native.md) uses compiled evaluation. It proves the same packing bound with 40 additional compiler assumptions. The exact proof above avoids those assumptions by using both sets of blocks through a pair of points in the difficult case.

The [16-page research draft](Packing-43-Exact-32.pdf) gives a separate computer-assisted argument for 32. The PDF’s statement that formalization was incomplete describes the stage at which it was written. The [later kernel proof](lean35/Kernel.md) uses different intermediate lemmas. [TeX source](Packing-43-Exact-32.tex) is included.

D. R. Stinson obtained 32 blocks by deleting two points from R. D. Baker’s 45-point construction. The proposed advance is the exclusion of 33. Every larger packing contains 33 blocks, so one obstruction suffices. The binary incidence vectors have distance $14-2|B\cap C|$, making the condition equivalent to at most one shared point. No priority, peer review or OpenGoat acceptance is claimed.

## What has been checked

| Part | Evidence | Scope |
|:---|:---|:---|
| 32 blocks | [Explicit witness](verification/packing32.csv), Python and [Lean](lean/Packing43.lean) | All 496 block pairs, with the finite witness checked by kernel reduction |
| Exact maximum | [Packing, code and capacity theorems](lean35/Exact43.lean) | [373-module proof](lean35/kernelAudit.tsv). The final two finite exclusions are [documented here](lean35/Verification.md). |
| Upper bound 34 | [Lean theorem](lean35/Bound34.lean) and [projection argument](lean35/Smaller.lean) | Unconditional. A 35-block family would yield 24 rows with at most ten disjoint pairs. |
| Upper bound 35 | [Lean proof and certificates](lean35/README.md) | Unconditional. The degree-seven obstruction uses 56 and 793 normalized cases. |
| Standalone array theorem | [Sharp24.lean](lean35/Sharp24.lean) | Among 24 words of length seven on six symbols with pairwise agreement at most one, the minimum number of unordered pairs disagreeing in every position is exactly 14. Lean verifies both the lower bound and an example attaining it. |
| Restrictions at 34 | [OnlyProfile.lean](lean35/OnlyProfile.lean) | Exactly 16 disjoint pairs. Between one and six blocks have at least two disjoint neighbors, and no block has more than four. |
| Compiled proof of 32 | [Lean reduction](lean35/SparseExact.lean) and [three finite tests](sparse/Sparse.md) | The [40 Lean computations](lean35/Exact43Native.lean) discharged the finite premise with compiler trust. |
| Array inequalities | [Lean reductions](lean/Moments.lean) | Shifted moment bound and the case reductions for 23 and 24 rows |
| Lemma A | [23-row search](lemma/Unified.md) | At least twelve pairs agree nowhere. An array attaining twelve is included. |
| Lemma B | [Main run](exact/extension/README.md) and [clique audit](exact/audit/README.md) | No extension from the specified 21-row cases. The two programs share parts of the initial enumeration. |
| Structural deductions | [Lean reduction](lean35/Reduction.lean) | Includes the four- and five-point exclusions. The Lean version uses the stronger ten-permutation extension hypothesis. |
| Final contradiction | [Conditional Lean theorem](lean/Terminal.lean) | Proved from explicit structural assumptions listed in the [Lean notes](lean/README.md) |
| Capacity threshold | [Lean equivalence](lean/Packing43.lean) | The displayed capacity estimate on 43 fixed cells at separation 13 admits $N\le k+32$ exactly when a 33-block packing is impossible. |

Both exact proofs avoid the original [extension premise](lean35/Extend.lean). The earlier C++ search is useful as a separate calculation. A separate OpenGoat proposal requests the 33-block obstruction. The previously accepted result on task `b7073d28c0a8` belongs to its original contributor.

## Latest verification

For the exact result use [Kernel.md](lean35/Kernel.md). For the 40 cases use [Native.md](lean35/Native.md). For the preceding 183 Lean modules use [these instructions](lean35/README.md). The [sparse checker](sparse/Sparse.md) includes a separate reproduction procedure. A further [exploratory reduction to 23 rows](sparse/Next23.md) and [C++ test](sparse/next23.cpp) concern the intermediate bound of 33. This exploratory material requires review and is outside the Lean proof.

## Reproduce the finite parts

Run from this directory on 64-bit Linux with Python 3.10 or later, g++ with C++20 and OpenMP, and assertions enabled. The Python and C++ replays need no additional packages or network access. The scripts build temporary executables. Allow several minutes or longer for complete replays.

```sh
sha256sum -c SHA256SUMS
python3 check_exact.py --quick
python3 exact/coverage.py
python3 check_exact.py --threads 4
python3 check_exact.py --audit --threads 4
```

The quick command checks saved counters, construction, examples and positive controls. The coverage command independently checks which seed triples and pairs are used by each program, plus all 16,410,601 ordered tail-agreement counts. The next command reruns both finite lemmas including the optimized extension search. The last command adds the simpler extension audit. It suffices to run the last command for all three full searches. The 21-row runs count array visits with repetitions. The main calculation checks at least ten complete outside rows in the five-row case. The paper and audit use eleven or more. The conditional Lean proof uses ten or more.

[Separate Lean instructions and local axiom checks](lean/README.md) use Lean 4.36.0 with a pinned mathlib revision.

## Where to check the earlier computer-assisted argument

Start with the two finite statements on page 2. Check the coverage of the 40 seed triples, the discounts for members of the current permutation group, and the deletion argument on page 6. Then check the five-class overlap count on page 7, the deficit cases on pages 8–12 and the elimination of 22 retained rows on page 13. The main computation and audit use different extension tests. An independent enumeration of the completed arrays would be particularly valuable.

[Cross-checks and two shorter arguments](exact/alternatives.md) show how the 24-row computation can replace the 23-row search, and how the extra ten-row case simplifies two deductions. The paper keeps the eleven-row threshold covered by both extension implementations. [Local graph checks](exact/neighborhoods.py) revisit the four- and five-clique cases and every graph on the six missed points. Run `python3 exact/neighborhoods.py` and compare with [the saved output](exact/neighborhoods.txt).

The normalization follows A. Sadhu, [Optimal Hexary Packing Arrays](https://arxiv.org/abs/2608.01606v3). The lower construction uses the deletion idea from D. R. Stinson, [Pair-packings and projective planes](https://doi.org/10.1017/S1446788700021728). The proof does not use a code table as a premise. Full references appear on page 16.

## Separate results

- [A classification of 24-row arrays with at most 15 missed pairs](arrays24/README.md) gives four normalized outputs, all related by explicit relabelings. The single proposed class has 14 missed pairs. Replay with `python3 arrays24/verify.py --threads 4`.
- [An alternative derivation of the 22-row limit](exact/reduction.md) uses the [integer profile check](exact/profiles.py). Page 7 of the paper dispenses with this enumeration.

## Earlier paper and supplements

The [earlier paper](Packing-43-Bound-33.pdf) and [its source](Packing-43-Bound-33.tex) prove the weaker proposed bound of 33 and explore additional parameters. The newer paper supersedes its discussion of what remains unresolved. Run `python3 reproduce.py --all --threads 4` to include the earlier split checks, the 25-row check and the eight-block replacement search.


- [Unified proof and search](lemma/Unified.md) documents all 40 starting cases, the grouped permutation search, the exact acceptance test and the connection to 43 points. The 12 depth-18 visits in unified.txt are final checks, all rejected. The paired files sharp23.txt and sharp23.py give and check an equality example.
- [Search I](lemma/split/Search-I.md) and [Search II](lemma/split/PA23-high.md) document the split approach. Search I enumerates permutation cliques before assigning first symbols. Search II and the unified program share grouping and budget logic. All searches use the same normalization. They are related implementations.
- [The construction](verification/construct.py) produces the blocks in packing32.csv. Labels run from 0 to 42. The table has no header. Passing --write regenerates it. The direct clique check tests deletions of up to three blocks.
- The separate trades.cpp checks every seven-set and every deletion set of up to eight original blocks. Changes are indexed by 32-bit masks. For increasing bit positions p₁,…,pₜ the rank is Σ binomial(pᵢ,i), with positions starting at zero and i starting at one. The log changes.txt begins with the histogram of original blocks conflicting with each nonoriginal seven-set. The local exclusion does not apply to unrelated packings.
- The optional verify.cpp reproduces the seven-column upper bound of A. Sadhu, [Optimal Hexary Packing Arrays](https://arxiv.org/abs/2608.01606v3), §§2 and 4, with the reduction on page 11 of the first paper. In full-run.txt each row gives seed, available permutations, recursive calls, six checked/visited counts at sizes 13 through 18, total complete selections and accepted selections. These are different counters from those in the original paper.
- [Search for 33](next/README.md) reduces the original remaining case to extending 21-row arrays. The C++ program can test new seeds. The 1,771 recorded tests use one explicit 23-row example.
- [Adjacent parameters](related/siblings.md) gives proposed upper bounds 28 on 41 points and 31 on 42 points using Gao’s classification. Its arithmetic checks assume Gao’s results. That classification was not reproduced and is unnecessary for the principal theorem.
- [Balanced arrays](related/balanced.md) derives a permutation representation and determinant obstructions. [An alternate bound](related/packing.md) uses this reduction and a direct check of 9,408 grid cases.

