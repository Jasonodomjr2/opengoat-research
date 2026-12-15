# A(46,12,7) = 45

**15 December 2026 · Lean kernel proof published for review**

The maximum number of seven-element subsets of 46 points with pairwise intersections of size at most one is **45**. A family of 45 exists and no family of 46 exists. For blocks B and C the Hamming distance between their incidence vectors is 14 − 2|B ∩ C|, so this is the constant-weight code parameter A(46,12,7).

## Review the theorem

- [Direct proof archive](kernel-2026-12-15/Packing46-Direct.zip) with all 1,987 local Lean source modules, toolchain and dependency pins, a build script and replay records. Start here.
- [Ordinary set statement](kernel-2026-12-15/Maximum46.lean) and [indexed statement](kernel-2026-12-15/Kernel46.lean)
- [Lean output](kernel-2026-12-15/Maximum46-lean.log) and [replay record](kernel-2026-12-15/Maximum46-leanchecker.log)
- [Explicit existence and impossibility test](kernel-2026-12-15/CheckPublicClaim.lean) and [test output](kernel-2026-12-15/statement-test.log)
- [SHA-256 checksums](kernel-2026-12-15/SHA256SUMS)

Lean 4.36.0 and leanchecker accepted `Packing46.KernelContinuation.maximum_46_kernel` and `Packing46.Review.maximum_packing` with no outstanding hypotheses. The reported dependencies are exactly `propext`, `Classical.choice` and `Quot.sound`. The result uses no compiler-generated computation axioms. The [coverage report](kernel-2026-12-15/coverage.log) records all 21,601 Case A representatives and 52,666 Case B indices.

## Rebuild the direct proof

Download the direct archive and SHA256SUMS into one directory. On Linux with Git, elan and Python 3.10 or later, run the following.

```sh
grep '  Packing46-Direct.zip$' SHA256SUMS | sha256sum -c -
unzip Packing46-Direct.zip
cd Packing46-Direct
python3 -B verify.py
lake update
lake exe cache get
lake env python3 -B verify.py --rebuild --jobs 4
```

The first Python command audits saved evidence. The last command recompiles and replays every local module in a fresh directory. A full run can take many hours. See the archive README for memory settings and a shorter test of the construction.

## Verification history

The [original argument](https://github.com/Jasonodomjr2/opengoat-research/tree/9183d9c4a8d2ad2c93b4d8e14a392fd2258b3d2e/packing46) and [intermediate checkpoint](https://github.com/Jasonodomjr2/opengoat-research/blob/8885f9bf103554ab431a400ee67b11ddfa173721/packing46/STATUS.md) remain available. The final theorem supersedes the earlier lists of open cases. The archives preserve the verified files byte for byte, including labels that identified them as private review copies before this public release.

For the full staged history, download [part 00](kernel-2026-12-15/Packing46-Lean.zip.part-00), [part 01](kernel-2026-12-15/Packing46-Lean.zip.part-01) and [part 02](kernel-2026-12-15/Packing46-Lean.zip.part-02). Reassemble them in that order next to SHA256SUMS.

```sh
cat Packing46-Lean.zip.part-00 Packing46-Lean.zip.part-01 Packing46-Lean.zip.part-02 > Packing46-Lean.zip
grep '  Packing46-Lean.zip$' SHA256SUMS | sha256sum -c -
```

## Attribution and review

Jason Odom (Jasonodomjr2) directed the project. ChatGPT developed the arguments, software, formal proofs and exposition. The 45-block lower bound was known. Independent rebuilds, checks of the statement and references to earlier determinations of this parameter are welcome. This release makes no claim of historical priority, independent peer review or official OpenGoat acceptance.
