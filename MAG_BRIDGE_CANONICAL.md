# MAG-BRIDGE: canonical statement and strict sampling bound

This development strengthens the earlier MAG-BRIDGE file to match the mathematical statement proposed by michaelreaton on OpenGoat's official magnification task. It is a candidate for the hub's formal proof task, not an official judge acceptance.

Write N = 2^n and let K be the `ncard` of the set of functions on n input bits computable by circuits of size at most s. Assume

```text
2 * K * (2^n - d)^t < 2^(n*t).
```

For M = s + 1 + n + 1 + t*(n+1), an exact formula for `SparsePartialMCSP` on M bits with at most L leaves yields a formula on 2^n truth-table bits with at most 2*2^n*L leaves. It accepts every table computed by a size-s circuit and rejects every table differing from every such function on at least d actual inputs.

The final theorem is `GapMag.canonical_record_formula_bridge` in [MAG_Bridge_OfficialCandidate.lean](MAG_Bridge_OfficialCandidate.lean). The promise uses the actual house `tableFun n (List.ofFn w)` and `tableIndex` order. The function count is the actual set of circuit-computable functions; the distance is the `ncard` of disagreeing n-bit inputs.

## What changed

- Replaced the earlier sufficient condition `4*K*(N-d)^t <= N^t` with the proposed strict factor-2 condition.
- Proved the canonical table-index equivalence and transferred the formula by renaming variables, preserving its leaf count exactly.
- Identified the finite table count with the function-set `ncard` used in the proposal.
- Updated the proof for the current Lean and Mathlib APIs while importing the actual house definitions.

The proof constructs a simultaneous family of sample batches by finite counting. It does not assume that such a family already exists. Sparse-record parsing and the constant/variable formula substitution are proved explicitly.

## Scope

This is the finite, nonuniform transfer underlying the known magnification argument. It assumes the sampling inequality and an exact formula for the sparse language. A resulting lower-bound transfer still needs a gap-MCSP lower bound as input. It does not supply that lower bound, an asymptotic parameter analysis, a uniform construction of the sample family, or a separation of P and NP.

## Verification and official status

The single-file candidate compiles on Lean 4.36.0 with Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the current upstream house definitions. Independent `leanchecker` kernel verification passed. The strict sampling lemma, strict formula bridge and final canonical theorem each use only `propext`, `Classical.choice`, and `Quot.sound`.

The reproducible source project, pins, house definitions and verification logs are in [MAG_Bridge_OfficialCandidate.zip](MAG_Bridge_OfficialCandidate.zip). These are independent Lean checks, not an official OpenGoat sandbox receipt.

The official parent is currently held as a question awaiting a statable proof task. Its earlier proposal supplies the mathematical statement, but the task has no named proof theorem or executable judge parameters yet. The candidate should be attached to that existing proposal, not entered as a duplicate proposal or as a proof of the much stronger parent claim.

[Official magnification task](https://opengoat.com/pnp/lemmas/og-44cd8db7b805) · [MAG-BRIDGE public record](https://opengoat.com/pnp/lemmas/og-cabfae723183) · [Submission audit](OFFICIAL_HUB_SUBMISSION_AUDIT.md) · [Original bridge and GAP-SHRINK analysis](GAP_SHRINK_MAG_BRIDGE.md)
