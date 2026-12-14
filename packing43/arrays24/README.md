# A 24-row classification at small leave size

**Jasonodomjr2 with ChatGPT · Separate computer-assisted result for review**

Consider arrays on six symbols with seven columns and 24 rows, each pair of rows agreeing at most once. Write $e$ for the number of pairs agreeing nowhere. The proposed classification for $e\le15$ has a **single equivalence class, with $e=14$**. Equivalence allows permutation of rows and columns and separate symbol relabeling within each column. The proof of the 43-point bound does not require this classification.

The normalization follows [A. Sadhu, Optimal Hexary Packing Arrays](https://arxiv.org/abs/2608.01606v3). The statement here concerns leave size and uniqueness in that range. We make no priority claim.

## A short reduction

The following short proof uses Lemma A. The [alternative reduction](../exact/alternatives.md) proves the same result without Lemma A and is [checked in Lean](../lean/Moments.lean).

First $e\ge14$. If $e\le11$, deleting any row violates [Lemma A](../lemma/Unified.md). If $e=12$ or $13$, delete a row with at least one or two leave edges respectively. Such a row exists by the sum of degrees. This again leaves a forbidden 23-row array.

We claim that if $e\le15$, either a class has size six or some class of size five is incident with at most seven leave edges. Suppose otherwise. Use $L=2e$, $s_C$ for the size of a class $C$, $t_C$ for its sum of leave degrees and $z_C=t_C-2(4-s_C)$. The [shifted-square inequality](../exact/reduction.md) with $n=24$ gives

$$
\sum_C z_C^2 \le L^2 + 5L + 192.
$$

In each column the six $z_C$ sum to $L$ since the six class sizes sum to 24. A five has $z_C\ge10$. There can be at most three fives in a column since each has $t_C\ge8$ and the column has just $L\le30$ incidences. If there are $b$ fives, Cauchy's inequality on these and their complement gives

$$
\sum_{\text{one column}} z_C^2-\frac{L^2}{6}
\ \ge\ \frac{6b}{6-b}\left(10-\frac{L}{6}\right)^2.
$$

For $b=0$ use the ordinary six-term Cauchy inequality. With $b>0$, the minimum in the relaxed problem occurs when all distinguished entries equal 10, since the overall mean is at most five.

| Fives | Maximizing column shape | Maximum agreeing pairs | Excess over 36 | Minimum square cost above mean |
|---:|:---|---:|---:|---:|
| 0 | 4 4 4 4 4 4 | 36 | 0 | 0 |
| 1 | 5 4 4 4 4 3 | 37 | 1 | 30 |
| 2 | 5 5 4 4 4 2 | 39 | 3 | 75 |
| 3 | 5 5 5 4 4 1 | 42 | 6 | 150 |

Concentrating the sizes of non-five classes up to four maximizes their agreeing pairs. Each excess agreement costs at least 25. At least $276-15=261$ pairs agree, nine more than $7\cdot36$. This requires a total excess square cost of at least 225. But the available excess is at most

$$
192+5L-L^2/6\le 604/3 <225 \qquad (28\le L\le30).
$$

This proves the claim. The optional arithmetic check in [profiles.py](../exact/profiles.py) separately rejects all 11,440 multisets of column shapes under the same contrary assumption.

## Finite part

Check six marks first. All 18 outside tails must be permutations. With no six, normalize a five having at most seven incident leave edges. At least twelve of the nineteen outside rows have permutation tails. Enumerate $12\le p\le19$ and reserve $19-p$ edges for the other tails. It is safe to allow additional edges touching the five as long as the total stays at most 15.

[all.cpp](all.cpp) uses the ordered groups on pages 4–5 of the [paper](../Packing-43-Exact-32.pdf). Group sizes are at most six or five respectively. Nonpermutation candidates are a tail and an allowed first symbol. At the start of that recursion the sum of the cheapest assignments to the required number of distinct tails is a lower bound. Each new candidate costs its misses against earlier outside rows plus the number of zeroes beyond two. Future pair costs are nonnegative. The recursive list is kept in increasing order and trimmed after each choice. Assertions guard scratch space.

| Marked rows | Seed triples | Recursive calls | Permutation selections | Starts of completion | 24-row outputs |
|---:|---:|---:|---:|---:|---:|
| 6 | 40 | 1,034,512 | 0 | 0 | 0 |
| 5 | 40 | 397,393,215 | 22,488,308 | 214 | 4 |

The four normalized outputs in [all.out](all.out) all have exactly 14 pairs agreeing nowhere and 262 pairs agreeing once. [iso.py](iso.py) verifies each pair, finds relabelings and checks exact set equality against the first output. Each line of [maps.txt](maps.txt) gives the zero-based output number, the images of first-column symbols 0 through 5, the common images of tail marks 1 through 5 with zero fixed, and the order in which to read the six tail positions numbered 1 through 6.

## Reproduction

Run `python3 arrays24/verify.py --threads 4` from the parent directory to compile and replay both searches. Use `--quick` for the saved arrays, explicit maps, profiles and counters alone. The two text logs have columns for seed, recursive calls, complete permutation selections, completion starts and output count. For the version above rerun Lemma A with `python3 reproduce.py --threads 4`. Keep all assertions enabled.
