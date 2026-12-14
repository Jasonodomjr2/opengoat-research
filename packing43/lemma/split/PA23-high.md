# The high-incidence cases for 23 rows

This note treats a seven-column array on six symbols with 23 rows. Two distinct rows may agree in at most one column. Join rows that agree nowhere, and suppose this graph has at most eleven edges. A class is the set of rows with a fixed symbol in a fixed column. Include all 42 classes, even empty ones. Assume every class has size at most five. The companion check in Search-I.md treats size six and the case of at most five uncovered incidences at a size-five class.

Write \(d_i\) for a row’s graph degree, \(L=\sum_i d_i\le22\), \(V=\sum_i d_i^2\), and \(t_C=\sum_{i\in C}d_i\). No two rows in a class are adjacent. Thus \(t_C\) counts uncovered pairs with exactly one endpoint in \(C\).

## A size-five class has at most seven uncovered incidences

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

## Checking six and seven incidences

Choose a size-five class with \(t_C=6\) or \(7\). Put its column first. In each remaining column the five rows have distinct symbols. Relabel them so the rows have constant tails marked 1 through 5, reserving 0 for the unused symbol in that column. This normalization is also used in A. Sadhu, [Optimal Hexary Packing Arrays](https://arxiv.org/abs/2608.01606v3).

Each of the 18 other rows can use each mark at most once. If its tail contains \(z\) zeroes it misses exactly \(z-1\) marked rows. Thus a permutation tail misses none, while every other tail misses at least one. The number \(p\) of permutation tails lies between 11 and 17. The remaining 18 rows have at most five uncovered pairs among themselves, at most four if \(p=11\) since then \(t_C=7\).

The accompanying C++ program enumerates these possibilities. It uses only integer comparisons and generates candidates directly. It suffices to enforce the class size bound in the first column when excluding candidates.

1. **Seeds.** Order the five available first symbols by nonincreasing number of permutation tails. The largest class of permutations has at least three rows. Normalize a chosen triple in it by permuting the tail coordinates so its first row is the identity. Enumerate all second and third permutations disagreeing everywhere with the first and one another. Permuting the triple and simultaneously relabeling marks 1 through 5, then normalizing again, preserves all conditions. The least representatives in this enumeration give 40 seeds. The symbol 0 remains distinguished.
2. **Permutation classes.** Try each possible \(p\) and each possible largest class size from three to five. Append the other permutations of that first class in index order, without requiring them to follow the seed indices. Choose subsequent class sizes in nonincreasing order, including empty classes, requiring enough capacity for the remaining rows. The other classes are internally sorted. Break ties between equally sized classes after the seeded class by ordering their least indices. There is no tie restriction involving the seed.
3. **Pair conditions.** Keep candidate tails that agree at most once with every selected tail. A tail joining a class must agree nowhere in its tail with every row of that class. Its cost is the number of earlier tails with which it agrees nowhere, minus the number in its own class. This counts precisely the new uncovered pairs. The search subtracts this cost from the remaining budget.
4. **Budget pruning.** After adding a permutation, compute each potential future permutation’s cost against the selected rows. Discount all rows in the current class if it can still enter that class, respecting agreement, capacity and index order. Otherwise it must pay the full cost. This gives a lower bound independent of future choices. Discard candidates over budget. Require enough future candidates, enough eligible to finish the current class, and enough budget to pay the cheapest required number of lower bounds. Future pairs can only add to cost.
5. **Other tails.** Generate every tail with at least two zeroes and no repeated mark. Append them in increasing index order, checking agreement with all earlier tails and trying all five first symbols. The excess number of zeroes over two in these tails may not exceed \(p-11\), since even before adding the excess they contribute \(18-p\) incidences. At completion require six or seven incidences and at most eleven uncovered pairs overall.

No branch reached 18 outside rows. The 40 seed searches completed 1,838,766 selections of grouped permutations, including symmetrically repeated cases. These are search counts, not a classification up to isomorphism.

## Reproduction

Run from the directory containing the source and expected output. OpenMP parallelizes the independent seeds. Sorting removes scheduling differences. Each line records the seed index, the numbers of recursive calls at depths 3 through 18 inclusive, and the number of completed selections of grouped permutations. A surviving candidate causes exit status 2.

```sh
g++ -O3 -std=c++20 -fopenmp check23.cpp -o check23
OMP_NUM_THREADS=4 ./check23 > observed.log
sort -n observed.log > observed.txt
diff -u check23.txt observed.txt
```

