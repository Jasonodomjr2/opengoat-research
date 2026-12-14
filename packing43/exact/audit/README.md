# Direct clique audit for Lemma B

**Jasonodomjr2 with ChatGPT · Reproduction supplement**

This run covers the 21-row cases actually used in the [proof](../../Packing-43-Exact-32.pdf). With a six-row class there are 15 permutation tails. In the absence of a six, use a five-row class with at least eleven complete outside rows, testing 11 through 16 permutation tails. The total number of pairs agreeing nowhere is at most twelve.

Use `python3 exact/audit/verify.py --threads 4` in the research directory. Use `--quick` for the known positive control and saved log checks alone. Each run uses 40 representative triples, indexed from zero. The verification script compares every count after removing elapsed time and sorting by seed.

## What overlaps the principal run

The seed triples, sorted groups, permutation lower bound and portions of the recursion are shared. See [the principal run](../extension/README.md) for the normalization and the budget for repeated-zero tails. This version drops the extra stabilizer and dominance reductions. It waits until the permutations are complete before charging lower bounds for nonpermutations beyond the one reserved edge each. It tries every choice of omitted group for every completed array, including choices which would already exceed the degree limit.

## What differs

[The extension code](independent.hpp) marks every point pair already occurring together as forbidden. It constructs all 7-cliques among the other pairs on points 0 to 41. Point 42, the center of the six pencil blocks, is excluded. Thus the search allows degrees above six for all noncentral points. It applies no disjoint-pair budget or deficit constraints during extension. For each generated block it keeps all later candidates meeting it at most once, recursing to depth six. Any extension with the required degree cap would occur here.

| Case | Array visits | Omitted groups tested | Candidate blocks | Clique recursion calls | Extensions |
|:---|---:|---:|---:|---:|---:|
| Six marks | 146,074 | 1,022,518 | 3,457,280 | 1,844,543 | 0 |
| Five marks | 10,538 | 73,766 | 439,508 | 387,176 | 0 |
| Total | 156,612 | 1,096,284 | 3,896,788 | 2,231,719 | 0 |

Counts include repetitions. Each log row gives the seed index, array recursion calls, complete selections of permutations, starts of nonpermutation recursion, completed arrays, column trials, candidate blocks and extension calls. Any witness terminates the program with a nonzero status after checking the six new blocks against all previous ones.

The separate [positive control](control.cpp) takes 27 blocks from the 32-block construction, asks the same clique routines to restore five and checks the resulting 496 pairs in Python. The main evidence for coverage remains the mathematical reduction and source review. This is a related computation with a different extension test.
