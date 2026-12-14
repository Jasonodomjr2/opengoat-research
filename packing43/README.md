# Linear packings of seven-sets on 43 points

**Jasonodomjr2 with ChatGPT · Research draft · 13 December 2026**

The proposed bound is 32 ≤ A(43,12,7) ≤ 33. The main paper and the source code are included here for review. The upper bound relies on an exhaustive integer computation. The computational upper bound is a research draft awaiting independent review. The precise status of 33 remains unresolved.

## What Lean verifies

[Lean source and instructions](lean/README.md) give a locally checked 32-block construction and an exact reduction. Under the width-48 capacity estimate with 43 fixed cells and separation 13, the universal inequality N ≤ k + 32 holds if and only if there is no 33-block packing. OpenGoat recorded a proposal for the reduction. No project verdict or priority is claimed.

## Start here

Read pages 1–5 of [the paper](Packing-43-Bound-33.pdf) for the upper bound. The key finite lemma is that exactly 12 is the minimum number of pairs agreeing nowhere in a 23-row packing array over six symbols with seven columns. Page 6 gives the lower bound and a search around that construction. Pages 7–11 are a generalization with a separate, weaker numerical application. The TeX source contains the mathematics. The PDF adds headers, page numbers and bookmarks.

## Reproduce the result

Use Python 3.10 or later, g++ with C++20 and OpenMP, and an ordinary 64-bit Linux environment. Run from the extracted directory. No network, third-party Python packages or solver needed. Keep Python and C++ assertions enabled.

```sh
python3 reproduce.py --quick
python3 reproduce.py --threads 6
python3 reproduce.py --all --threads 6
```

The first command validates saved log totals, arithmetic, positive controls, the sharp 23-row array, the 32-block construction, the 1,771 extension attempts, and auxiliary checks. The second also reruns the complete unified exclusion of at most eleven uncovered pairs. This is the principal verification command. The last adds both split searches, the separate 25-row check and the eight-block replacement search. Allow several minutes or longer for the full suite and at least 2 GB free memory. Programs compile in a temporary directory and compare complete normalized output with the recorded logs.

## Files and interpretation

- [Unified proof and search](lemma/Unified.md) documents all 40 starting cases, the grouped permutation search, the exact acceptance test and the connection to 43 points. The 12 depth-18 visits in unified.txt are final checks, all rejected. The paired files sharp23.txt and sharp23.py give and check an equality example.
- [Search I](lemma/split/Search-I.md) and [Search II](lemma/split/PA23-high.md) document the split approach. Search I enumerates permutation cliques before assigning first symbols. Search II and the unified program share grouping and budget logic. All searches use the same normalization. They are related implementations.
- [The construction](verification/construct.py) produces the blocks in packing32.csv. Labels run from 0 to 42. The table has no header. Passing --write regenerates it. The direct clique check tests deletions of up to three blocks.
- The separate trades.cpp checks every seven-set and every deletion set of up to eight original blocks. Changes are indexed by 32-bit masks. For increasing bit positions p₁,…,pₜ the rank is Σ binomial(pᵢ,i), with positions starting at zero and i starting at one. The log changes.txt begins with the histogram of original blocks conflicting with each nonoriginal seven-set. The local exclusion does not apply to unrelated packings.
- The optional verify.cpp reproduces the seven-column upper bound of A. Sadhu, [Optimal Hexary Packing Arrays](https://arxiv.org/abs/2608.01606v3), §§2 and 4, with the reduction on page 11. In full-run.txt each row gives seed, available permutations, recursive calls, six checked/visited counts at sizes 13 through 18, total complete selections and accepted selections. These are different counters from those in the original paper.
- [Search for 33](next/README.md) reduces the outstanding case to extending 21-row arrays. The C++ program can test new seeds. The 1,771 recorded tests use one explicit 23-row example.
- [Adjacent parameters](related/siblings.md) gives proposed upper bounds 28 on 41 points and 31 on 42 points using Gao’s classification. Its arithmetic checks assume Gao’s results. That classification was not reproduced and is unnecessary for the principal theorem.
- [Balanced arrays](related/balanced.md) derives a permutation representation and determinant obstructions. [An alternate bound](related/packing.md) uses this reduction and a direct check of 9,408 grid cases.

## Independent review priorities

Check the deficit identity on page 2, the inequality on page 3 and coverage under the 40 starting triples. Audit the discount for choosing a future row in the current class in unified.cpp. An independent proof or exhaustive search for the 23-row lemma would be especially useful. The programs provide repeatable computations, not proof-assistant certificates.

The primary external references are on page 6. The main reduction does not require Gao’s classification, Brouwer’s six-set classification or Sadhu’s numerical upper bound. The normalization of a five-row class explicitly follows Sadhu. The lower construction follows Stinson’s deletion from Baker’s semiplane.
