# A(41,12,7) = 26

**Jasonodomjr2 · December 16, 2026 (Mountain time) · Formal proof for public review**

The largest binary code of length 41 with exactly seven ones per word and minimum Hamming distance at least 12 has **26 words**. Equivalently, one can place 26 seven-element blocks on 41 points with each pair of points used at most once. No family of 27 exists.

[Download the proof archive](Packing41-Lean.zip) · [SHA-256 checksums](SHA256SUMS) · [Mathematical argument](PROOF.md) · [Definitions and construction](kernel/lean/Final41.lean) · [Final theorem](kernel/lean/NoCoreFinal41.lean) · [Axiom report](evidence/NoCoreFinal41.log) · [Replay summary](evidence/replay_stale_run.out)

## The formal statement

Inside the namespace `FortyOne`, the proof ends with

```lean
theorem A_41_12_7 : IsGreatest {n : ℕ | ∃ C, BinaryCode C ∧ C.card = n} 26 :=
  A_41_12_7_of_computations fivePencil noCore
```

`BinaryCode` imposes the two conditions above on a finite set of Boolean words indexed by `Fin 41`. Two supports sharing $t$ points give Hamming distance $14-2t$. Thus the distance condition allows disjoint blocks and blocks meeting in one point. `IsGreatest` includes both existence and optimality.

The upper bound rules out every 27-block family by a reduction to a grid and two certified finite searches. [BridgeFive41.lean](kernel/lean/BridgeFive41.lean) proves `fivePencil`. [NoCoreFinal41.lean](kernel/lean/NoCoreFinal41.lean) proves `noCore` and supplies both arguments to the earlier conditional theorem. The final theorem has no hypotheses. Some source comments describe intermediate stages of the development.

## Evidence and scope

| Check | Recorded result |
|---|---|
| Toolchain | Lean 4.36.0 with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Build and replay | 578 project modules compiled. All 578 passed `leanchecker` against their imports. |
| [Local dependency list](evidence/final_closure.txt) | 542 project modules including the final module |
| Axioms reported for the theorem | `propext`, `Classical.choice`, `Quot.sound` |

Lean checks the finite certificates in the proof. The recorded replay covers this project's modules. It relies on the installed Lean and mathlib dependencies. The release audit checked the two example codes, regenerated certificate data and inspected the saved compiler and replay records. It did not perform an additional Lean replay. The proof is offered for independent review. No claim of priority or peer review is made.

## How to check the result

Extract the complete `Packing41-Lean.zip` and enter `Packing41-Lean/`. Use the archive for all commands. The repository displays selected files for browsing. The archive contains 162 Lean sources, the generators and inputs for the remaining 416, the pinned dependency manifest, and per-module compiler and replay records. The 420 generated certificate files include four already present. The [source hash list](evidence/lean-sources.sha256) covers all 578.

1. **Offline inspection.** With Python 3.10 or newer, run `python3 verify.py`. It checks the internal manifest, all 325 pair distances in each example, the saved replay results and the axiom reports.
2. **Offline generation.** On Linux with Bash and GNU coreutils, run `bash build.sh --generate-only`. The script creates a new work directory, generates the certificates and compares all 578 source hashes. This step alone checks no Lean proofs.
3. **Fresh compilation and replay.** With Git, Python, elan, the pinned Lean toolchain with `leanchecker`, and network access for dependencies and the mathlib cache, run `JOBS=2 bash build.sh`. This includes generation, so the previous step is optional. Allow several hours and enough space for mathlib and compiled modules. The script prints the work directory and writes fresh logs under its `kernel/logs/`. A successful run ends with `Verified FortyOne.A_41_12_7. Replayed 578 project modules.` followed by the log path.

## Contributions and sources

- **Jordan Boisclair** provided the known lower bound. [A. E. Brouwer’s constant-weight code table](https://aeb.win.tue.nl/codes/Andw.html) links to the [26-word construction](https://aeb.win.tue.nl/codes/cwc/d12/a41.12.7.26). The [local copy](boisclair26.csv) uses zero-based coordinates. The proof checks it directly. A [second example](found26_e6.csv) is included for comparison.
- **Jasonodomjr2** directed the research and brought the approach developed with ChatGPT for the earlier 43- and 46-point problems.
- **Claude** developed the 41-point reduction, programs, certificates and Lean proofs. Claude Opus performed the recorded rebuild and replay.
- **ChatGPT** helped with the earlier approach and reviewed the definitions, regenerated data, audited the supplied records and prepared this release and proof outline.

## Source provenance

The original working archives had the SHA-256 digests below. These identify the inputs used to prepare the public package, which omits private working notes. The public ZIP has its own digest in the repository's `packing41/SHA256SUMS`.

```text
ece9bc732820569562a30810c80ff7624349e56286529afa4ebbce3dd45ca9c5  Packing41-checkpoint.zip
529b29b15296fa1635a0ecf89af14220bdf4b7021a54179520f0e165aa146461  Packing41-verification-logs.zip
```
