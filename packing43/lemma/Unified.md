# A lower bound on uncovered pairs in 23-row hexary packing arrays

Research notes for Jasonodomjr2. **At least 12 unordered pairs of rows agree nowhere** in any seven-column hexary packing array with 23 rows. This note gives the reduction and one unified integer search.

Suppose for contradiction that we have a seven-column array on six symbols with 23 rows. Two distinct rows may agree in at most one column. Join rows that agree nowhere, and suppose this graph has at most eleven edges. A class is the set of rows with a fixed symbol in a fixed column. Include all 42 classes, even empty ones. A class has size at most six because the rows in it must differ in each other column. The arithmetic argument below handles arrays with all classes of size at most five. A six-row class is addressed directly in the permutation search.

Write \(d_i\) for a row’s graph degree, \(L=\sum_i d_i\le22\), \(V=\sum_i d_i^2\), and \(t_C=\sum_{i\in C}d_i\). No two rows in a class are adjacent. Thus \(t_C\) counts uncovered pairs with exactly one endpoint in \(C\).

## Locating a class for the search

Assume first that every class has size at most five.

Write \(s_C=|C|\) and \(w_C=4-s_C\). Counting agreements gives
\[
\sum_C s_C=161,\qquad
\sum_C s_C^2=667-L,\qquad
\sum_C w_C=7,\qquad
\sum_C w_C^2=51-L.
\]
Each row \(i\) satisfies \(\sum_{C\ni i}w_C=d_i-1\), since it meets \(22-d_i\) other rows. Thus \(\sum_C w_C t_C=V-L\). Counting covered row pairs with weights \(d_i d_j\) yields
\[
\sum_C t_C^2=6V+L^2-2\sum_{ij\text{ edge}} d_i d_j
\le 4V+L^2+L.
\]
Indeed \(d_i d_j\ge d_i+d_j-1\) on every edge. Consequently \(z_C=t_C-2w_C\) satisfies
\[
\sum_C z_C=7L-14,\qquad \sum_C z_C^2\le L^2+L+204.
\]

Suppose every size-five class has \(t_C\ge8\). A column has at most two such classes since its class totals sum to \(L\). With zero, one or two size-five classes, the largest possible numbers of agreeing pairs in a column are 33, 35 and 38. These follow by filling the remaining classes to size four before using another class, which maximizes the sum of the binomial coefficients. If there were at most four size-five classes in total, at most \(7\cdot33+4\cdot(5/2)=241\) pairs could agree. At least \(\binom{23}{2}-11=242\) pairs must agree.

Select five size-five classes. The sum \(A\) of their \(z_C\) is at least 50. Cauchy’s inequality on them and their complement gives
\[
\sum_C z_C^2\ge \frac{A^2}{5}+\frac{(7L-14-A)^2}{37}
\ge500+\frac{(7L-64)^2}{37}.
\]
The middle expression increases for \(A\ge50\), since its minimum is at \(5(7L-14)/42<50\). Subtract the earlier upper bound and multiply by 37. The gap is \(12L^2-933L+15048\), decreasing on \([0,22]\) and still 330 at 22. This contradiction proves the claim.

## Turning a class into a permutation constraint

Choose a size-six class if one exists. Otherwise choose a five-row class with \(t_C\le7\) as above. Put its column first. In each other column the chosen rows have different symbols. Rename symbols independently so each chosen row has a constant tail. Call these constants marks, using 1 through 5 in the five-row case. No outside tail can repeat a mark. This normalization is also used in A. Sadhu, [Optimal Hexary Packing Arrays, §§2 and 4](https://arxiv.org/abs/2608.01606v3).

With six chosen rows, every one of the 17 other tails is a permutation of the six symbols. The outside rows use at most five first symbols. Each class has size at most six. Among the outside rows there are at most 11 uncovered pairs. This is the **17-permutation test**.

With five chosen rows, each of the 18 other tails contains at least one zero. If it contains \(z\) zeros it misses exactly \(z-1\) chosen rows. The sum of these costs is \(t_C\). Each nonpermutation tail costs at least one, so there are at least 11 permutations. **If there are 17 or 18 permutations, restrict to any 17.** They satisfy the preceding 17-permutation test, since deleting rows cannot increase the number of uncovered pairs. Thus there is no need for an 18-permutation branch.

It remains to test \(11\le p\le16\) permutations, with at most five rows in any class. There are \(18-p\) nonpermutations, so the outside rows can contribute at most \(11-(18-p)=p-7\) uncovered pairs among themselves. The search reserves that budget, and at completion checks the actual number of incidences with the chosen class as well.

## Enumerating the cases

1. **Seeds.** Order the five available first symbols by nonincreasing number of permutation tails. The largest class of permutations has at least three rows. Normalize a chosen triple in it by permuting the tail coordinates so its first row is the identity. Enumerate all second and third permutations disagreeing everywhere with the first and one another. Permuting the triple and simultaneously relabeling marks 1 through 5, then normalizing again, preserves all conditions. The least representatives in this enumeration give 40 seeds. The symbol 0 remains distinguished.
2. **Permutation classes.** Try each possible \(p\) and each possible largest class size from three to five, or through six for the 17-permutation test. Append the other permutations of that first class in index order, without requiring them to follow the seed indices. Choose subsequent class sizes in nonincreasing order, including empty classes, requiring enough capacity for the remaining rows. The other classes are internally sorted. Break ties between equally sized classes after the seeded class by ordering their least indices. There is no tie restriction involving the seed.
3. **Pair conditions.** Keep candidate tails that agree at most once with every selected tail. A tail joining a class must agree nowhere in its tail with every row of that class. Its cost is the number of earlier tails with which it agrees nowhere, minus the number in its own class. This counts precisely the new uncovered pairs. The search subtracts this cost from the remaining budget.
4. **Budget pruning.** After adding a permutation, compute each potential future permutation’s cost against the selected rows. Discount all rows in the current class if it can still enter that class, respecting agreement, capacity and index order. Otherwise it must pay the full cost. This gives a lower bound independent of future choices. Discard candidates over budget. Require enough future candidates, enough eligible to finish the current class, and enough budget to pay the cheapest required number of lower bounds. Future pairs can only add to cost.
5. **Other tails.** Generate every tail with at least two zeroes and no repeated mark. Append them in increasing index order, checking agreement with all earlier tails and trying all five first symbols. The excess number of zeroes over two in these tails may not exceed \(p-11\), since even before adding the excess they contribute \(18-p\) incidences. At completion require at most seven incidences and at most eleven uncovered pairs overall. The 17-permutation test needs no additional tails.

All 40 seeds were checked, with 44,071,274 recursive calls and 1,895,958 completed selections of grouped permutations, counting repetitions. No branch completed the 17-permutation test, and none yielded a valid system with 11 through 16 permutations. This exhausts the alternatives. Exactly 12 depth-18 entries in the log reached the final check of the total number of uncovered pairs. These all fail the limit of 11. One of them supplies the equality example in `sharp23.txt`, with the five marked rows restored. Run `python3 sharp23.py` to verify that precisely 12 pairs agree nowhere and 241 agree once. Thus the minimum is 12.

## Application to 43 points

The 23-row lemma alone suffices for the following application. For any array with \(r\ge 23\) rows, the expected number of uncovered pairs on a uniformly sampled set of 23 rows is \(e\binom{23}{2}/\binom r2\). If \(e\le r-12\), the expectation is at most 11 because

\[
 11\binom r2- (r-12)\binom{23}2
 =\tfrac{11}2(r-23)(r-24)\ge0.
\]

This would give a 23-row subarray with at most 11 uncovered pairs, impossible.

Suppose a packing of 34 seven-sets on 43 points has the property that two blocks share at most one point. The graph joining disjoint blocks has at most 16 edges. Indeed with \(f=6-d\) for every point degree d, summing \(f\) gives 20 and

\[
 e=\binom{34}{2}-\sum\binom{6-f}{2}=16-\sum f(f-1)/2.
\]

The subtracted terms are nonnegative even at \(f=-1\). Point degrees are at most seven since each incident block uses six fresh companions. A degree-seven point would give seven disjoint groups of six companions. Each of the other 27 blocks chooses one point in every group, giving 27 array rows. The disjointness graph has at most 15 edges in this case because the saturated point contributes one to the subtracted sum. This contradicts the sampling bound with \(r=27\). Therefore all degrees are at most six.

For a regular point x of degree six, its six incident blocks give six disjoint groups of six companions. Six further points remain unused. If the sum of their deficits is at least three, the 28 outside blocks take at least one unused point each and at most 33 such incidences are available. At most five blocks take more than one. Keep the \(r\ge23\) outside blocks taking exactly one. They meet each of the six groups in exactly one point, giving seven-column array rows. Each of the \(28-r\) omitted outside blocks misses at least one incident block, accounting for distinct edges removed from the disjointness graph. The array has at most \(16-(28-r)=r-12\) uncovered pairs, impossible by the sampling bound.

It remains to show that such a regular point exists. Write \(f=6-d\) for the deficit of a point, \(M\) for the number of positive deficits and \(D=\sum\binom f2\). The total deficit is 20, giving \(20-M\le D\). The number of disjoint block pairs is \(\binom{34}2-\sum\binom{6-f}{2}=16-D\). For a block B let k be its number of low (positive-deficit) points and F the sum of its deficits. A low point y has \(6(1+f_y)\) points never paired with it. Among the other \(M-1\) low points exactly \(\sum_{B\ni y}(k_B-1)\) are paired with it. Summing the regular–low uncovered pairs with weight \(f_y\) gives

\[
 W=260+12D-20M+\sum_B(k_B-1)F_B.
\]

Since \(\sum_B k_B=6M-20\) and \((k-1)F\ge k(k-1)\ge4k-6\), this implies \(W\ge4M-24+12D\ge56+8D\). If all regular points had uncovered deficit at most two then \(W\le2(43-M)\le46+2D\), a contradiction. Thus the finite-array obstruction excludes 34 blocks without using an external numerical bound. Any larger packing would contain such a subfamily.

## Reproduction

Run from the directory containing the source and expected output. OpenMP parallelizes the independent seeds. Sorting removes scheduling differences. Each line records the seed index, the numbers of recursive calls at depths 3 through 18 inclusive, and the number of completed selections of grouped permutations. A surviving candidate causes exit status 2.

```sh
g++ -O3 -std=c++20 -fopenmp unified.cpp -o unified
OMP_NUM_THREADS=4 ./unified > observed.log
sort -n observed.log > observed.txt
diff -u unified.txt observed.txt
```

An optional independent arithmetic check enumerates the 31,824 multisets of seven allowed column shapes with each size-five class required to have at least eight incidences. For each fixed column it minimizes the shifted square sum using nonnegative integer class totals summing to \(L\), with empty classes fixed at zero. Starting at the class lower bounds, each added unit goes to the smallest current shifted value because the marginal costs increase by two at every step. This computes a lower bound even when only a subset of the possible totals can come from an actual array. No profile meets the upper bound.

```sh
python3 profiles23.py > observed-profiles.txt
diff -u profiles23.txt observed-profiles.txt
```

## Positive control

The optional control runs the same search with a relaxed budget of 15 uncovered pairs, restricted to two seeds and a six-row first group in the 17-permutation test. It compiles an isolated copy of the source with a correspondingly larger histogram, extracts a witness, restores the six constant rows and checks all 253 unordered row pairs with Python. Exactly 15 are uncovered. The control exercises the successful search path without changing the proof calculation.

```sh
python3 control.py > observed-control.txt
diff -u control.txt observed-control.txt
```
