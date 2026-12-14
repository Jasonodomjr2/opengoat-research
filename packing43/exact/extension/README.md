# When a 21-row array cannot extend to 33 blocks

**Jasonodomjr2 with ChatGPT** · Computer-assisted finite search

## Statement

An array has 21 rows, seven columns and six available symbols per column. Distinct rows agree at most once. At most 12 unordered pairs agree nowhere. A class comprises all rows with a given entry in a given column. Call an outside row *complete for a class* if it agrees once with every row of that class.

Choose any one column to omit. Interpret the seven columns as seven disjoint groups of six points each. Take the 21 rows as seven-point blocks. Add a 43rd point and the six blocks consisting of that point and an entire non-omitted group.

We check that **no six additional seven-point blocks can complete this to 33 blocks** meeting pairwise in at most one point, with point degrees at most six, in either of these cases.

* Some class has size six.
* Some class has size five and at least ten outside rows are complete for it.

This test has no lower bound on the sum of deficits in the omitted column. It covers all choices of that column. It makes no claim about arrays that meet neither condition.

## The reduction

For a regular point (degree six) in a hypothetical 33-block packing, delete its six incident blocks. Their residual groups of six and the unused group of six give the seven columns above. Keep all outside blocks taking exactly one point per group. Write N for their number. Every discarded outside block misses at least one of the original six blocks, accounting for at least 27 − N distinct disjoint pairs. The whole packing has at most 18 disjoint pairs. Indeed, if f = 6 − d for each point of degree d, then Σf = 27 and the number of disjoint pairs is

    binom(33,2) − Σ binom(6−f,2) = 18 − Σ binom(f,2).

So the array has at most N − 9 pairs agreeing nowhere. If N ≥ 21 and a class satisfies either condition, reduce to 21 rows while retaining the class. Delete an outside row that misses a member of the class whenever possible. Once all outside rows are complete, delete an endpoint of any remaining uncovered pair, or any outside row when no such pair remains. Class members agree with one another, so an outside endpoint is always available. The bound N − 9 persists after each deletion. In the five-row case at least ten complete outside rows remain, since once all outside rows are complete there are at least 16 of them. Restoring the deleted rows would give one of the extensions checked below.

## Choosing representatives

First handle any class of six. Otherwise every class has at most five members because a class cannot exceed six. Move the selected class's column to the front and assign the class symbol 5. Its rows differ in each other column. Relabel those columns independently so that each marked row has a constant tail of length six. In the five-row case use marks 1 through 5, with 0 the spare symbol. This normalization follows A. Sadhu, [Optimal Hexary Packing Arrays](https://arxiv.org/abs/2608.01606v3), §§2 and 4.

An outside tail may not repeat a mark. With six marks, all 15 outside tails are permutations. With five, every tail contains at least one zero. A tail with z zeroes misses z − 1 marked rows. Exactly the complete outside rows are permutations. Let p be the number of permutations and r the remaining number of outside rows. In the five-row case r = 16 − p, with 10 ≤ p ≤ 16. Reserve one missed pair per nonpermutation. The remaining budget of 12 − r must cover all missed pairs outside the marked class, plus z − 2 for each nonpermutation.

Group the permutations by first symbol into at most five groups of size at most the number of marks. Within a group their tails must disagree everywhere. If a largest group contains at least three permutations, select a triple from such a group. Otherwise p = 10 and the five groups are all pairs.

Normalize one member of a chosen triple or pair to the identity by permuting the six tail positions. Permuting the selected rows and simultaneously renaming the marks 1 through 5, then restoring the first row to the identity, gives 40 triple types and five pair types, with 0 always fixed as a symbol. Keeping 0 distinguished even with six marks is safe because it uses a subgroup of the allowable relabelings.

For triple seeds, take the lexicographically least normalized triple among all triples in largest groups. The function `dominated` prunes a branch once a smaller representative is present in a group tied for largest. Permuting tail positions and marks preserves the representative. These programs enumerate representatives with repetitions, so the number of visits need not be a number of isomorphism types.

In the all-pairs branch choose a pair minimizing the number of incident missed pairs among the ten permutations. There are at most six missed pairs among those rows. The five incidence counts sum to at most 12, and the smallest is at most two. Normalize that pair without imposing any ordering between its representative and the other pairs. If its current incidence is i, reject i > 2 and future permutations that would increase it above two. The final total among permutations is at least ceil(5i/2) by minimality, an additional bound on the residual budget for nonpermutations.

## Ordering and pruning

The seeded group is first. Order others by nonincreasing size, breaking ties by least permutation index. Use lexicographic indices, with permutations preceding nonpermutations. Append additional members of the seeded group in increasing order without comparing them with the seed. Within each subsequent group, sort every member. For the five-mark tests the first appended permutation is chosen least within its orbit under the seed's setwise stabilizer. This is possible by minimizing over all stabilized choices, re-sorting the groups and their remaining members after each relabeling. The seeded rows may be reordered back to their original order. This extra restriction is absent from the six-mark run.

* During permutation search a candidate carries the number of selected tails it misses. When selected it discounts the earlier rows of its own group, with which it must disagree throughout the tail. Filtering removes all multiple agreements. The all-pairs branch can also drop candidates no greater than the first index of the current pair when that first row is appended, since the pair is sorted and future pairs start higher.
* Each potential future permutation pays its number of misses so far, discounting the current group only when it can still enter it. Summing the cheapest required number of such costs gives a lower bound. Pairs between future rows cannot reduce this sum. The search checks enough eligible rows remain for the current group and all groups combined.
* A nonpermutation paying zero beyond its reserved unit has exactly two zeroes. It disagrees in its tail with every permutation of its assigned group and agrees once with every other permutation. The masks `prevfree`, `current`, `future` keep those still capable of that behavior when assigned to an earlier group, the active group or a future group respectively. The union size overestimates or equals the number that can be used freely, since identical tails cannot repeat. Other nonpermutations must each cost at least one extra. Both the current budget and its remainder after the permutation lower bound must suffice.
* Enumerate every tail with at least two zeroes and no repeated mark. Keep the tails compatible with the selected permutations. For each possible first symbol charge all missed pairs to the permutations and the excess zeroes. Require enough distinct candidates and bound their total cost below by summing the cheapest choices of symbol for the required number of tails. Append in increasing order, enforcing class capacities, charging each further missed pair and removing candidates agreeing twice. All 21-row completions enter the lift search.

## Lifting a completion

In `lift.hpp`, each of the 42 noncentral points has a bit mask of allowed points, excluding its own column and any point that shares an array row with it. A column already containing a point used six times must be the omitted one. Any additional block avoids the center (already of degree six), takes at most one point from each non-omitted group and takes at least one from the omitted group. Choose its nonempty subset in the omitted group first. Then generate the remaining points in increasing order from the common allowed sets. The masks enforce at most one agreement with each existing row. Membership in the same omitted group is permitted among the initially chosen points.

If the omitted subset has t elements then the new block misses t − 1 of the six central blocks. It also misses exactly the array rows outside the union of the row masks of its points. This counts every disjoint pair involving the fixed 27 blocks and the candidate. The recursion tries increasing lists of compatible candidates, deleting intersections of size at least two and points that have reached degree six. A candidate's stored cost increases by one each time a disjoint predecessor is chosen. The remaining budget is 18 minus all disjoint pairs already counted. The nominal upper limit of nine on the sum of t − 1 follows from the 36 available incidences in the omitted group minus 27 outside blocks. No further condition on this group is imposed.

## Reproduction

Run `python3 verify.py --threads 4` in this directory, with Python 3.10 or later and a C++20 compiler with OpenMP. Use `--quick` to check the saved totals and run the controls alone. The commands retain assertions. No external packages or network access are required. The logs have these columns in order.

1. Seed index
2. Recursive search calls
3. Complete selections of grouped permutations
4. Starts of the nonpermutation recursion
5. Array completions
6. Omitted-column choices reaching candidate generation
7. Extension candidates
8. Calls to the extension recursion

The executable also prints elapsed seconds, which are removed when comparing logs. Exit 2 indicates a witness. The reproduction script accepts only normal completion with no witness.

The standalone positive control recovers 32 blocks from a known packing and checks all 496 pairs in Python. The guided control also checks that the normalized permutations from that packing survive the triple engine's pruning, allowing its observed 16 uncovered pairs and asking for five further blocks. These controls exercise successful paths. They do not certify exhaustiveness, which rests on the reduction and the search code.
