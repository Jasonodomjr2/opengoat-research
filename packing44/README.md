# The maximum on 44 points is 38

**Project direction by Jason Odom (Jasonodomjr2) · 13 December 2026 · For independent review**

Jason directed the investigation and requested formal verification. OpenAI’s ChatGPT applied the standard Johnson bound to the 43-point result, wrote the verification programs and Lean code, ran the local checks and drafted the report. Jason does not claim to have personally derived or independently verified the proof. See [AI disclosure, prior work and credits for all three results](../PACKING.md).

[One-page proof and construction](Packing-44.pdf) · [Lean theorem](Exact44.lean) · [Verification log](Exact44.log) · [38 blocks as CSV](packing38.csv)

A family of seven-element subsets of a 44-element set has at most **38** members if any two intersect in at most one point. This maximum is attained. Equivalently, the largest binary code of length 44, minimum Hamming distance at least 12 and constant weight 7 has size $A(44,12,7)=38$.

## Corollary of the 43-point theorem

**Upper bound.** Suppose there are $m$ blocks. For each point, keep the blocks that avoid it. Each of the 44 resulting families lives on 43 points, so it contains at most 32 blocks by [the 43-point theorem](../packing43/lean35/Exact43.lean). Each original block survives exactly $44-7=37$ deletions. Counting the surviving blocks over all deletions gives

$$
37m \le 44\cdot32=1408=37\cdot38+2.
$$

Thus $m\le38$. This is the point-deletion argument from [the 42-point proof](../packing42/Packing42Verified.lean), adapted to indexed families. The Lean proof imports the 43-point result directly.

**Lower bound.** The construction of size 38 was already known. See Smith, Hughes and Perkins, [Table 10, row 44](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v13i1a2/pdf#page=15) (2006). One can also delete a single point and the seven blocks through it from Baker’s 45-point configuration, described in [Stinson (1984), p. 33](https://doi.org/10.1017/S1446788700021728).

For an explicit check, retain the [32 blocks on points 0 through 42](../packing43/verification/packing32.csv) and add six more blocks containing the new point 43. [Witness44.lean](Witness44.lean) checks all 38 blocks by kernel reduction. Of the 703 pairs, 672 intersect in one point and 31 are disjoint. These give distances 12 and 14 respectively, since the distance between two incidence vectors is $14-2|B\cap C|$.

## What Lean proves

| Theorem in `Packing44` | Statement |
|---|---|
| `exists38` | A concrete packing of 38 blocks exists. |
| `point_deletion` | A bound on $n$ points gives a counting inequality on $n+1$ points. |
| `packing44_le38` and `no39` | Every such packing has size at most 38, ruling out 39. |
| `maximum` | The maximum packing size is 38. |
| `A44` | The maximum binary code size is 38 under the [same code definition as for 43](../packing43/lean35/Binary43.lean). |

The [axiom report](Exact44.log) for the maximum and code theorem lists only `propext`, `Classical.choice` and `Quot.sound`. The proof uses the [kernel version of the 43-point result](../packing43/lean35/Kernel.md). It has no compiler-evaluation assumptions.

## Reproduce the checks

For a quick check of the example, run `python3 packing44/verify44.py --example-only` from the repository root. This compares the CSV with the Lean literals, checks point pairs and computes distances. It does not prove the upper bound.

For a clean rebuild, start at the repository root on 64-bit Linux with elan and Python 3.10 or later. Use the [pinned mathlib revision](../packing43/lean35/lakefile.toml) and [Lean toolchain](../packing43/lean35/lean-toolchain).

```sh
cd packing43/lean35
lake update
lake exe cache get
lake env python3 verify43.py --jobs 3 --replay
lake env python3 ../../packing44/verify44.py
```

If the 43-point build is already available, run only the final command in `packing43/lean35`. The [verification script](verify44.py) checks all 373 local source hashes against the [43-point audit](../packing43/lean35/kernelAudit.tsv). It uses the 372 dependency modules to rebuild `Exact43`, `Witness44` and `Exact44` in a temporary directory, checks the reported axioms and replays each of these three modules with `leanchecker`. The recorded run used the previously checked 43-point dependencies via `--imports`. It did not repeat the full 373-module build.

## Attribution

The contribution here is the formal verification of a corollary. Ankan Sadhu’s [Theorem 1.1](https://arxiv.org/pdf/2608.01606v3#page=2) also gives an [alternative deduction](../PACKING.md#an-alternative-deduction-for-44-points) of the upper bound. The Lean proof uses the 43-point result. This release makes no claim of historical priority, independent peer review or OpenGoat acceptance.
