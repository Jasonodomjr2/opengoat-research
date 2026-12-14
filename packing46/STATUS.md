# 46-point packing verification checkpoint

**Snapshot: 14 December 2026. Formal verification remains unfinished.**

The proposed result is **A(46,12,7) = 45**: at most 45 seven-element subsets of a 46-element set can have pairwise intersections of size at most one.

This update publishes the complete saved verification supplement to the [original computer-assisted proof package](https://github.com/Jasonodomjr2/opengoat-research/tree/9183d9c4a8d2ad2c93b4d8e14a392fd2258b3d2e/packing46). It records progress and preserves the unfinished work. It does not announce a completed end-to-end Lean proof or OpenGoat acceptance.

## Download and provenance

- [Complete cumulative checkpoint: Packing46-CentralB.zip](checkpoints/2026-12-14/Packing46-CentralB.zip)
- [Archive SHA-256](checkpoints/2026-12-14/SHA256SUMS)
- Original public base commit: `9183d9c4a8d2ad2c93b4d8e14a392fd2258b3d2e`.

The saved-artifact receipt is dated **2026-12-14 09:58:42 UTC**, or **2:58:42 a.m. in Boise (MST)**. That is the checkpoint's save time. The GitHub commit adding this page and archive records the later publication of this supplement. The earlier public proof-package commit was dated 08:05:42 UTC and the repository push was recorded at 08:07:49 UTC; those earlier times apply to that original package.

The ZIP is preserved byte for byte: **12,187,867 bytes**, **563 files**, including **426 Lean source files**. Its SHA-256 is:

```text
75a4190b799693ce3c89c28e0434a09caea091a2d79e1f9499f14ce09556e4bb
```

ZIP integrity and all five internal SHA256SUMS manifests were checked for this publication. Expensive Lean computations were not rerun as part of this publication; the status below is supported by the saved theorem statements and verification logs.

## Recorded verification status

| Component | Status in the saved checkpoint |
| --- | --- |
| A 45-block construction and preliminary upper bound of 46 | Proved in Lean |
| Reduction of every hypothetical 46-block family to Case A or Case B, including disconnected possibilities | Proved in Lean |
| Case A central coverage | Direct kernel proof covers all 21 reduced batches and 21,601 catalog representatives |
| Complete Case A coloring calculation | All 21,601 checks passed in 36 compiler-assisted intervals |
| Case B central coverage | Completed with two native computation dependencies; the earlier projection normalization and three projection profiles have direct kernel proofs |
| Final Case B group/slot batches | 19 of 53 batches passed, covering 18,560 of 52,666 catalog entries |
| Final Case B work still pending | 34 batches covering 34,106 entries, followed by NativeSlots and Full46 |
| Final maximum theorem | Source exists, but the endpoint is explicitly unverified |

The latest status inside the ZIP is `packing46/verification/classify/README.md`; `classify/pending.txt` lists the unverified modules, and `classify/logs/native.log` records the completed compiler-assisted modules. Earlier READMEs are retained as historical checkpoints.

The direct kernel route is less complete. Its integrated Case A result covers 82 coloring indices (0 through 79, plus 4067 and 21598), leaving 21,519 checks. The remaining Case B projection, matching and group computations are also explicit premises in that route. Compiler-assisted evaluation introduces additional computation dependencies; it should not be described as a proof using only the three standard Lean axioms.

The conventional searches and certificate replays are recorded as complete. The original searches leave 81 Case A arrangements and six Case B arrangements, all excluded by local certificates. The pending work concerns the full formal verification chain. Batch and entry counts do not measure a percentage of the whole proof or predict the remaining runtime.

## Reproduction

This ZIP is a cumulative supplement. Apply it to the original public base commit, which also contains the required sibling `configuration-cuts` sources. It pins Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
git clone https://github.com/Jasonodomjr2/opengoat-research.git
cd opengoat-research
cp packing46/checkpoints/2026-12-14/Packing46-CentralB.zip ../
git switch --detach 9183d9c4a8d2ad2c93b4d8e14a392fd2258b3d2e
unzip ../Packing46-CentralB.zip
cd packing46/verification
sh classify/check.sh --inputs-only
```

See the archive's `classify/README.md` for the independent computational replay and Lean commands. A full replay can require many hours.

### Known replay-script issue

The saved `classify/replay.py` native-dependency filter allows names beginning `Native` or `Slots`, and the name `Full46`, but omits `SlotNative`. That module imports the already checked native Case A result, so the wrapper rejects its reported native dependencies even when Lean accepts the module. Before a fresh full native replay, the wrapper must recognize `SlotNative`, and its changed checksum must be reflected in `classify/SHA256SUMS`. The archived source has been left unchanged to preserve the original checkpoint. This is a runner issue; no new mathematical verification is claimed by documenting it.

## Attribution

Jason Odom (Jasonodomjr2) directed the project. ChatGPT developed the mathematical arguments, software, formal checks and exposition. This publication does not claim research priority, independent human review, a completed Lean theorem, or official OpenGoat credit for the proposed 46-point result.
