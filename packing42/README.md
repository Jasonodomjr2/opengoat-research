# A(42, 12, 7) = 30 — Seven-element sets on 42 points

**Project direction by Jason Odom (Jasonodomjr2) · 13 December 2026 · For independent review**

Jason directed the investigation and requested formal verification. OpenAI’s ChatGPT developed the proof arguments, wrote the search programs and Lean code, ran the local checks and drafted the report. Jason does not claim to have personally derived or independently verified the proof. See [AI disclosure, prior work and credits for all three results](../PACKING.md).

[Read the six-page proof](Packing-42-Verified.pdf) · [Inspect the complete Lean source](Packing42Verified.lean) · [Download the original review packet](Packing42-Review.zip) · [Check SHA-256 hashes](SHA256SUMS)

How many seven-element subsets of a set of 42 points can one choose if no pair of points occurs twice? Two sets may be disjoint or meet in a single point. Jordan Boisclair's [30-block example](https://aeb.win.tue.nl/codes/cwc/d12/a42.12.7.30) establishes attainability. The claim for review is that **no 31 blocks exist**. Together these statements give A(42,12,7) = 30. The argument requires no conjectured answer for 43 points.

The upper bound is offered for review. No priority, external peer review or OpenGoat acceptance is claimed.

This release preserves the original PDF, Lean source and review ZIP byte for byte. Their private-copy labels describe their preparation before public release. This page supplies the public description and links. The ZIP includes its own original README and checksums.

## Questions for a reviewer

1. **Earlier work.** Do you know a publication, preprint, pending table correction, or general theorem that already rules out 31? Equivalent formulations include the maximum number of edge-disjoint copies of K₇ in K₄₂, a 2-packing by seven-subsets on 42 points, and A(42,12,7). In checking [Brouwer’s table](https://aeb.win.tue.nl/codes/Andw.html), look for “Values of A(n,12,7)”.
2. **Mathematics.** Read pages 1–3 of the PDF. Does every putative 31-block packing yield at least 24 pairwise-intersecting lines with three noncollinear centers, each on seven lines? Do the remaining lines correspond to the candidates on the order-five Latin square? Compare [Gao (2018), §4.1.2](https://doi.org/10.37236/6473). His pure partial planes require exactly one common point per pair of lines. The original 42-point packing allows disjoint blocks.
3. **Formal statement.** Compare the question above with the explicit statement of `FortyTwo.packing42` in §20 of `Packing42Verified.lean`. Inspect the quantifiers, ground set, block size, and intersection limit. `FortyTwo.no31` excludes a family of 31. `FortyTwo.A_42_12_7` restates the optimum in terms of binary words.

A useful reply can be as short as a prior citation, a precise concern about a step, or a description of what you checked. For a replay, please record the source hash, compiler version, exit status and printed axiom lists. Please distinguish a successful build from a mathematical review or literature search.

## Run the single-file proof

The PDF and Lean file are the unedited project copies. Page 6 describes a larger internal archive with five checks, two proof formats and separate kernel logs. This smaller packet contains the complete single-file proof. Use the commands below in place of the archive-specific commands on page 6. No prebuilt proof files are supplied.

From this folder in a fresh environment with Git and [elan](https://github.com/leanprover/elan) installed, run the following. Network access is needed for the initial toolchain, Mathlib and dependency downloads.

```sh
lake update
lake exe cache get
lake env lean --version
lake env lean -j1 -s24000 Packing42Verified.lean
```

The toolchain file selects Lean 4.36.0. The Lake configuration pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Check for exit status zero and inspect the three final axiom reports. The expected dependencies are drawn only from `propext`, `Classical.choice` and `Quot.sound`. A genuinely independent check should also confirm that no extra hypothesis is present in the final theorem.

## Optional numerical checks

The single-file proof needs neither of these programs. The following checks were rerun when this packet was assembled. The Lean result is reported by the originating project. Its compilation was not repeated during packet assembly.

```sh
python3 -B checks/verify.py
g++ -std=c++17 -O3 checks/geometry.cpp -o geometry42
./geometry42
```

Python checks the 435 pairs of blocks and all 56 reduced Latin squares. The C++ program checks 161,280 labeled squares directly and uses GNU 128-bit integers. The outputs in `checks/` are supplied for comparison. The table and CSV use labels 1–42. Lean uses 0–41. These numerical checks alone do not establish the reduction from an arbitrary packing.

To check file integrity before running the commands, use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. The hashes identify this copy. They do not give a public date of disclosure.
