# Cross-checks on the proof of the 43-point bound

**Jasonodomjr2 with ChatGPT · Supplement to the [paper](../Packing-43-Exact-32.pdf)**

The paper uses Lemma A on 23 rows and the version of Lemma B with at least eleven complete outside rows. This supplement gives two substitutions aimed at independent checking. Neither changes the verification status of the full upper bound.

## 1. Substituting the 24-row calculation for the 23-row search

The [24-row reduction](../arrays24/README.md) can be made without any 23-row input. Write $L=2e$, $w_C=4-s_C$ and $z_C=t_C-2w_C$ as in the paper. For 24 rows,

$$
\sum w_C^2=48-L,\qquad \sum z_C^2\le L^2+5L+192.
$$

Suppose $L\le30$, no class has size six, and every five has $t_C\ge8$. In one column let $b$ be the number of fives, at most three. The six $w$ sum to zero and the only negatives are $b$ entries equal to $-1$. The sum of their squares together with those of the nonnegative entries is at most $b+b^2$.

The six $z$ sum to $L$. Put $v_C=6z_C-L$ so that $\sum v_C=0$ within this column. Each five has $v_C\ge30$. For any $u\ge0$,

$$
\sum v_C^2=\sum(v_C+u)^2-6u^2\ge b(30+u)^2-6u^2.
$$

| $b$ | Choice of $u$ | Lower bound on $\sum v_C^2$ | $450(b+b^2)$ |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 6 | 1,080 | 900 |
| 2 | 15 | 2,700 | 2,700 |
| 3 | 30 | 5,400 | 5,400 |

Sum over columns to obtain

$$
450(48-L)\le 36(L^2+5L+192)-42L^2.
$$

The left side exceeds the right by $6(30-L)^2+270(30-L)+1188$, a contradiction. The [Lean proof](../lean/Moments.lean) establishes this reduction directly as `classDichotomy24`. Its assumptions describe the 42 classes as a binary membership matrix. It does not invoke a result for 23 rows.

Thus the [24-row program](../arrays24/all.cpp) covers all cases with $e\le15$. Its only outputs have $e=14$. In particular $e\le13$ is impossible, without using Lemma A.

**Substitution on page 2.** A point of degree seven yields 26 rows with at most 17 leave edges. Two deletions of maximum-degree rows reduce this to 24 rows with at most 13 edges. At either step, if at least 14 edges remain then maximum degree is at least two. This contradicts the 24-row check.

**Substitution on page 7.** Suppose there are at least 23 retained rows. Delete endpoints of leave edges when possible and arbitrary rows otherwise, stopping at 23. The edge bound is now $e\le\max(0,14-D)$. If $e\le11$, the class dichotomy on page 3 supplies a six or a five with $t_C\le7$. Both contradict page 6, since a five has at least $18-7=11$ complete outside rows. Thus $e\ge12$ and the rest of page 7 applies. This uses the analytic reduction on page 3, which is proved in Lean as `classDichotomy`. No 23-row enumeration is needed in this variant.

## 2. Two shortenings using the ten-complete-row search

The [main extension run](extension/README.md) checks a stronger version of Lemma B with ten complete outside rows. The [clique audit](audit/README.md) uses eleven, so the following shortenings depend on the additional main-run branches.

**A shorter page 7.** Repeat the deletion argument on page 6 using ten in place of eleven. With 23 rows every five has $t_C\ge9$ and $z_C\ge11$. If there are at least five such classes, Cauchy's inequality as on page 3 gives

$$
\sum z_C^2\ge605+(7L-69)^2/37.
$$

The gap from the upper bound, multiplied by 37, is $12L^2-1003L+19598$, positive for $0\le L\le28$ and at least 922. At most four fives remain. At least one is needed since $7\cdot33<253-14$. The omitted-symbol count from page 7 gives at most six incidences plus one per other five omitted. Every five therefore omits at least three other fives. There must be exactly four and they are disjoint as sets of rows. Their leave degrees would sum to at least 36, exceeding $L\le28$.

**A shorter page 13.** Keep the argument through the proof that $N_x\ge21$ for every regular point, including the first two cases on page 13. If two covered regular points share a missed point, five rows through one survive at the other. At most six other rows can miss one of those five since $27-N_y\le6$. At least $21-5-6=10$ are complete, a contradiction. Thus the regular missed-point graph is a union of cliques. Minimum degree two and the exclusion of four-cliques imply that all components are triangles.

Now $a=2$ forces $h_x=4$ for every regular point. There are at least 16 regular points, hence at least six triangles. For two vertices in a triangle, at most three missed points are shared, by the five-class argument of page 9. One common neighbor is the third triangle vertex. The three sets of four exterior neighbors have pairwise intersections of size at most two, so their union has at least $12-3\cdot2=6$ points. These are low points, disjoint between triangles. This needs at least 36 low points, exceeding 27.

## 3. Checking the shared starting cases

Run `python3 exact/coverage.py` from the research directory. The script enumerates the 46,656 possible length-six words directly, identifies all allowed tails and constructs the matrix of agreement counts using six-bit incidence sets in a 36-position universe. It checks the full tables produced by the C++ initializers in six source files.

For seeds, choose the identity as the first permutation and enumerate all unordered choices of the remaining one or two permutations. The Python test traverses a graph of row exchanges and adjacent transpositions of marks 1 through 5. Sorting the columns restores the identity. These moves generate the normalization group used for triples and pairs. It compares all connected-component minima with the actual C++ seed lists.

[Output](coverage.txt) records 10,640 normalized triple selections in 40 components and 265 pair selections in five components. This independently tests the seed lists and agreement counts. The later recursive pruning and structural deductions are separate obligations.

## 4. Exhaustive checks on the small graphs

[neighborhoods.py](neighborhoods.py) offers a short independent check of the local case distinctions on pages 10–13. Run `python3 exact/neighborhoods.py` with assertions enabled and compare against [neighborhoods.txt](neighborhoods.txt). These tests use necessary conditions. A surviving pattern need not be realizable as a packing.

For a maximal clique of size $k=4$ or $5$, encode each point appearing in some $W_i$ by its deficit $f$ and the nonempty subset of clique members that miss it. If the subset has size $n$, the point lies on $e_y=6-f-k+n$ external blocks. A regular point has $n\le1$. Use all multisets of these types that fill each $W_i$ to $7-k$ points while keeping $h_i\le4$, having at most two exceptional points and allowing between zero and $33-6k$ external occurrences per point. The program orders types within the first set that still has empty places. It then applies the page 10 bound $|W_i\cap W_j|\le 5-k$ when $h_i,h_j\ge3$.

Test whether the $33-6k$ external block indices can be assigned in sets of size $e_y$ so that each $W_i$ meets every external block and two points appear together at most once. Indices having the same membership in all earlier assignments remain interchangeable, so choosing a prefix in each such class suffices. The result counters record patterns with at least one assignment, without counting the number of assignments.

| Clique size | Initial type patterns | After the cross-pair bound | Enough incidences to cover | Assignable |
|---:|---:|---:|---:|---:|
| 4 | 121,944 | 66,943 | 2,120 | 1 |
| 5 | 168,065 | 81,230 | 19,174 | 45 |

For four, only twelve distinct regular points remain. The parity argument on page 12 excludes this. For five, no exceptional point occurs in the surviving sets. An exceptional point outside all five sets would have $e_y=-1$. Consequently only $D=0$ remains, excluded on page 10.

The second check enumerates every labeled graph on the six missed points for each possible regular-neighbor count from two through six. It tests the matching and common-neighbor restrictions and the formula $T_x=6+h_x-p_x$. For $a=6$ it uses the page 12 bound of at most two blocks with $j_B=2$. It represents the positive $j_B$ values by listing those above one and padding the remaining sum with ones. Every such block must fit in an independent set of the graph. Every surviving count has $N_x\ge21$, and the only 21-row possibility has $a=h_x=3$ and one regular edge. The proof in the paper supplies the hypotheses of these tests and does not depend on their output.
