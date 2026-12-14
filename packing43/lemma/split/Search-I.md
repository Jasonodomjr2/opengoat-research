# Search I for Lemma A

Use this note together with PA23-high.md. Here a leave edge is a pair of rows that agree nowhere. The count ℓ(C) is the number of leave edges with an endpoint in class C. This file covers six-row classes and five-row classes with ℓ(C) at most five. See the main paper for the reduction and the separate unified verifier one directory above.

## Finite search on 23 rows

The method adapts the class normalization and clique search from A. Sadhu, [Optimal Hexary Packing Arrays, §§2 and 4](https://arxiv.org/pdf/2608.01606v3). The hypotheses and the acceptance test here concern a smaller array.

Choose the class B under test, put its column first, and call the other six entries of any row its tail. Within B each tail position has distinct symbols. Rename symbols independently in each position to make the tails of B constant, using distinct constants. Call the constants marked. An outside tail cannot repeat a marked symbol.

1. If B has size six, all 17 outside tails are permutations. Each meets all of B.
2. If B has size five and ℓ(B) ≤ 5, use 1 through 5 as marks and leave 0 unmarked. Each of the 18 other tails contains at least one zero. A tail with z zeros misses z − 1 members of B. Hence all 18 tails together use at most 23 zeros, and at least 13 of them are permutations. In this second case we may assume all classes have size at most five, as the first case separately checks a size-six class.

There are at most five other first symbols. In both cases three permutation tails share one of them. These three differ everywhere in pairs. The function `seeds` takes the identity as the first tail by permuting the six positions. It tries all compatible pairs of other tails. It considers all six orderings of these three rows and all 120 simultaneous relabellings that fix zero, each time renormalizing the first row to the identity by a permutation of positions. The smallest representative suffices, since every operation is invertible and preserves agreement counts. There are 40 representatives. Even with six marks, restricting to the subgroup fixing zero suffices.

For each representative, enumerate all compatible extra permutations. Edges in this search graph mean at most one agreement in the tail. Each desired set is a clique. The recursive search greedily colors the candidate graph, enumerates vertices in reverse color order and retains only earlier neighbors. A prefix using c colors supplies at most c more vertices to a clique. Branches are cut only if they cannot reach 13 permutations. The search would halt with an error if it reached 19 permutations. At every 17-permutation node it checks case 1. At every node with n = 13 through 18 permutations it checks case 2 by trying compatible subsets of 18 − n repeated-zero tails. A single such tail may use at most 23 − n − 2(17 − n) = n − 11 zeros. The recursion also reserves two zeros for each other tail still needed.

The completion test assigns the five available first symbols by backtracking, keeping the seed triple together. Tails agreeing once must have different first symbols. A class may contain at most six or five rows according to the case. The search tries one representative of unused first symbols, which are interchangeable. The number of uncovered pairs equals the number of outside tail pairs minus the pairs agreeing once in their tails and the pairs in the same first class, plus the sum of z − 1 over the outside tails. The code evaluates twice this number and accepts only values at most 22.

The run used **2,573,956,374 permutation-search nodes and 3,370,292 completion tests**, with no witnesses. Each line of `pa23.txt` records the zero-based representative, the number of additional candidate permutations, the number of recursive permutation-search nodes, six checked/visited counters for 13 through 18 permutations, the number of completion tests and the number of witnesses. The counters labeled checked are for case 2 after preliminary filtering. The total completion count includes both cases.

