# A smaller exact search for 33 blocks

The [first paper](../Packing-43-Bound-33.pdf) left 32 or 33. Page numbers below refer to that earlier paper. The [new draft](../Packing-43-Exact-32.pdf) proposes 32 and uses a larger [extension test](../exact/extension/README.md). This directory reduces the search for 33 to generating suitable 21-row arrays and trying six further blocks. The program solves only the second part for supplied arrays.

## Why 21 rows suffice

Assume 33 blocks. Page 5 of the paper excludes point degree seven. Write f = 6 − degree, M for the number of positive deficits and D for the sum of binomial(f, 2). Thus Σf = 27, D ≥ 27 − M, and the disjointness graph has 18 − D edges. A regular point has degree six. Let h(x) sum deficits over the six points never covered with a regular point x. For each block B let k count its points of positive deficit and F sum its deficits.

The weighted count from page 2 now gives

    W = Σ h(x) = 27(13 − M) + 12D + Σ (k − 1)F.

For integer k one has (k − 1)F ≥ k(k − 1) ≥ 6k − 12, including k = 0 when F = 0. Using Σk = 6M − 27 yields W ≥ 9M − 207 + 12D ≥ 36 + 3D. Since there are 43 − M ≤ 16 + D regular points, some x has h(x) ≥ 3.

Through x there are six blocks, each using six companions. Use the six companion groups and the six unused points as columns. Among the 27 other blocks, the sum of the numbers of unused points taken, minus one for each block, is 36 − h(x) − 27 ≤ 6. Thus at least 21 blocks take one point from each group. If N survive, the leave has at most 18 − D − (27 − N) = N − 9 − D edges. Deleting a row of positive leave degree whenever possible reduces to 21 rows with at most 12 − D uncovered pairs.

Consequently a 33-block example exists if and only if some 21-row array over six symbols in seven columns with at most one agreement per pair and at most 12 uncovered pairs can be extended in the test below. Necessity follows above. Sufficiency follows from checking every pair in the returned packing. Arrays with more uncovered pairs are also accepted as input by the test, which does not rely on this filter.

## Running the test

Compile with a C++20 compiler. Use one seven-digit row per line, alphabet 012345. The program checks input dimensions and all pairs. For a 21-row file it tries each of the seven columns in turn as the unused group. Any relabeling of rows, groups or symbols is immaterial.

```sh
g++ -std=c++20 -O3 lift.cpp -o lift
./lift < array21.txt
./lift --pairs < ../lemma/sharp23.txt > observed.csv
diff -u attempts.csv observed.csv
python3 test_lift.py
```

Points are numbered 0 to 41 in seven consecutive groups of six. Point 42 is the center. Start with the 21 array blocks and six blocks through the center, one per group except the unused group. A further block must form a seven-clique in the graph of as-yet unused pairs on the 42 noncentral points. Generate all such cliques in increasing point order. Form a second graph on these candidates where two are compatible if they meet at most once. Search it for six mutually compatible candidates by recursively keeping later neighbors. Every allowable extension is represented. Exit 0 indicates no extension, 1 prints a packing to standard error, 2 indicates invalid input and 3 a failed internal check.

## Recorded result

The 253 ways of deleting two rows from the equality example, times seven group choices, give 1,771 labeled tests. The CSV uses one-based row and column indices. Candidate list sizes ranged from 7 to 34. The clique recursion visited 28,863 nodes and found no extension. Repeated isomorphism types can occur. The data exclude these seeds only.

The control takes point 3 of the 0-based 32-block construction, obtains 21 rows and lowers the extension target from six blocks to five. It recovers a packing with 32 blocks and verifies all 496 pairs independently.

A next search should generate new 21-row arrays with at most 12 uncovered pairs, keeping one representative under independent symbol permutations in each column, column permutations and row permutations. Testing all seven unused groups avoids losing an extension when a column is renamed.
