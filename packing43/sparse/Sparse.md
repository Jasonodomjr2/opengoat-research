# Three finite array tests after the geometric reduction

Jasonodomjr2 with ChatGPT

The standalone C++ checker `Sparse.cpp` tests the exact finite cases in `Packing43.Sparse.Check`. The Lean theorem `Packing43.Sparse.sufficient` derives the three array statements `M5A`, `M5B` and `FifteenSearch` from that common premise. The theorem `Packing43.weakSparse` combines it with the point-degree cap and a separate 24-row premise `No13` to exclude a packing of 33 blocks. This program reuses parts of the normalized permutation search from `exact/extension/search.cpp`. It never constructs an extra seven-point block. The checks below are computational evidence for the three finite premises, separate from the Lean derivations. The shared code means this is not an independent reimplementation of the earlier search.

## Reproduction

Use a 64-bit machine with a C++20 compiler and assertions enabled. In this directory run

```sh
g++ -std=c++20 -O3 -march=native Sparse.cpp -o sparse
./sparse > replay.txt
diff -u Sparse.txt replay.txt
python3 SparseCoverage.py
```

A successful replay exits normally with code zero. Each seed line gives the test name, zero-based seed number, recursive calls, completed selections of permutation rows, starts of the extra-row search, and accepted selections. A selection can appear several times. The positive control uses 14 permutation rows with at most four missed pairs. The program requires at least one accepted selection there. It requires none in the three tests.

The Python audit uses Python 3.10 or later. It independently checks an explicit 14-tail control, including six constant marked rows. It reconstructs the 40 triple representatives by orbit traversal and compares all 16,410,601 ordered tail-agreement counts against bit masks generated from the 46,656 possible six-symbol words. It is adapted from `exact/coverage.py` and checks the initial tables only. The recursion and pruning still need mathematical review.

## Recorded counts

| Test | Recursive calls | Complete permutation selections | Accepted |
|---|---:|---:|---:|
| Positive control | 250,570 | 18 | 18 |
| M5A | 372,589 | 0 | 0 |
| M5B | 272,150 | 0 | 0 |
| FifteenSearch | 59,893,955 | 153,071 | 0 |

The control is an easier case. Its success shows the program can find positive examples within its search family. It cannot certify that the negative runs are exhaustive.

## Matching the Lean statements

Each ordinary row has a first symbol and a six-symbol tail. It may agree with another ordinary row in at most one of its seven positions. A miss is an unordered pair with no agreement. The Lean definition of `leave` counts both orders, so each miss contributes two. The first symbol has five available values because the marked rows use a sixth. The code numbers the available first symbols from 0 to 4. These labels are independent of the tail symbols. Row indices in the Lean table are immaterial since two equal rows would already violate the agreement bound.

**M5A.** Six constant marked tails account for six of 21 rows. The 15 ordinary tails are permutations. They each meet every mark once, and the marks meet one another in the first position. The directed leave bound of 12 therefore allows at most six unordered ordinary misses.

**M5B.** Six marks leave 16 ordinary rows with permutation tails. Every ordinary row has exactly one miss, so there are eight ordinary misses. The program checks the stronger assertion excluding all cases with at most eight, regardless of the individual degrees. This is precisely the 16-tail branch of `Sparse.FiveCase`.

**FifteenSearch.** Five constant marked tails account for five of 20 rows. There are 15 ordinary rows. In a tail, only symbol 0 may repeat. For some position α and available first symbol v, each row satisfies

\[
\mathbf{1}_{\text{first symbol}=v} + \#\{j\ne\alpha: \text{tail}(j)=0\}\le 1.
\]

There are at most five unordered ordinary misses, or six forming a matching. This is the directed bound of 12 together with the disjunction in the Lean statement. The implementation checks the condition on α and v at the last step after using its necessary consequences during the search.

Every ordinary tail in this test contains a zero, since the five nonzero symbols can each be used only once. A tail which is not a permutation therefore has exactly two zeros, one at α, and its first symbol differs from v. Call these extra rows. All extra rows agree at α, so they require distinct first symbols and there are at most four. A row with first symbol v has just one zero, at α. Thus that first symbol occurs at most once. At least 11 ordinary rows have permutation tails, as required in the Lean statement. A permutation with zero at α is allowed to have a first symbol other than v. All five first-symbol classes may have size up to six before applying the special restriction.

## Covering the permutations

1. Group the permutation rows by first symbol. Each group has size at most six since its rows must differ in each tail position. If k is the largest group size and p the number of permutation rows, then p ≤ 5k. In the five-mark test p ≤ 4k + 1 since v occurs at most once. Every test, including the control, therefore has k ≥ 3.
2. Choose a triple in a largest group. Permute the six tail positions to make the first row the identity. Enumerate all ways to choose the other two permutations so that the three disagree everywhere in their tails. The function `seeds` keeps the least triple under reordering the three rows, simultaneously renaming the marks 1 through 5, and restoring the identity. It finds 40 representatives. These transformations preserve admissibility, including the existence of a position α. Fixing the zero symbol with six marks only restricts the symmetry used.
3. Among all triples in all groups of size k, choose a least representative as the starting triple. The function `dominated` rejects branches producing a smaller representative in any such group. The group containing the starting triple is first. Order remaining groups by decreasing size and break ties by least permutation index. The initial group is exempt from the tie rule. Sort added members of each group by increasing index without comparing the initial group's added members to the seed indices.
4. Each candidate permutation stores its number of tail misses against the selected permutations. Reject a second agreement, counting first symbols. When adding to the current group, first require disagreement throughout the tail with every member of that group. Discount exactly its earlier members from the stored number of misses, because those pairs agree in the first symbol. For a future candidate the same discount is possible only if the current group has space and that candidate can still join it. All its other potential groups are empty. Taking the cheapest required number of future costs gives a lower bound because future pairs can only add costs.


## Extra rows in FifteenSearch

The initial list contains every length-six tail over 0 through 5 with two zeros and no repeated nonzero label. A tail already agreeing twice with any seed member is unusable. An extra row costing zero misses against the selected permutations must disagree throughout its tail with all members of its assigned first-symbol group and agree once with every permutation outside that group. The three masks propagated through the permutation recursion give the tails still able to do this for an earlier, current or future group. When a group ends, the earlier possibilities are united with the current ones. These masks may count impossible choices, but never lose a tail of zero cost in a valid completion. Since identical tails are incompatible, every required row beyond their union's size must consume at least one unit of the remaining budget.

At a complete permutation selection, `startExtras` checks every tail compatible with all those permutations and tries each possible first symbol. The cost is its number of missed permutations outside its own group. The cheapest cost per distinct tail supplies another lower bound. The extra rows are appended in increasing candidate order. They must have distinct first symbols because they all agree at α. Each additional pair is checked and charged once. The final test recomputes the ordinary misses, checks the matching condition if there are six, and tests every choice of α and v.

