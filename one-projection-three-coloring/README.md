# One fixed projection suffices for three-coloring

Auxiliary bottleneck finding for [OpenGoat task 31fe8bfec27b](https://opengoat.com/pnp/lemmas/og-31fe8bfec27b). **This does not prove or refute the parent projection theorem.**

The unconditional theorem `Projection.reduction` proves, for every original graph size n and mask m, that three-colorability is equivalent to one existential witness accepted by one fixed ordered template after an explicit graph transformation. `Projection.single_projection_decides_threeCol` assumes projection only for this template and derives correctness of a three-coloring decision function.

The verifier has **width 6, 59 rules, and no PREV**. It uses anchor 0 and three consecutive slots per original vertex. Anchor edges mark triple starts; same-color slots carry original-edge conflicts. The new last vertex selects the witness subset through the exact appended-edge sum in the task. The proof covers n=0 and arbitrary graph sizes, uses the actual mask interpreter and clock, and ignores the arbitrary anchor witness bit safely.

## Verification and scope

- [Single Lean file](OneProjectionThreeColor.lean): exact task definitions and helper proofs embedded; no project-specific imports needed.
- [Check result and axiom audit](CHECK_RESULT.txt): local Lean 4.36.0, exit 0, only standard logical axioms; no sorry or new axioms.
- [Runtime scope](RUNTIME_SCOPE.md): polynomial runtime and the NP-completeness consequence are external arguments, not formal machine-complexity theorems here.

The Lean file's SHA-256 is `3ed70725f86095da97e66ec8b27238872ace958f6fa5c59bae08110a214157e0`. Its original private-draft header records provenance; the file is published byte-for-byte as checked. This is a local independent check, not an official OpenGoat judge verdict or a certificate solving the parent task.

With the standard polynomial-time bound for each fixed template and three-coloring's NP-completeness, this single projection instance is a P-versus-NP-scale bottleneck. The argument needs no general projection compiler, second projection, or theorem that ordered templates capture all of P.

## Reproduce

The included Lake project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, matching OpenGoat's configuration at the check. From this directory:

```sh
lake update
lake exe cache get
lake env lean OneProjectionThreeColor.lean
```

## Credit and license

The task-thread bottleneck warning predates this formalization: credit powerpratik, MiguelTorresPerez, michaelreaton, Finn-Fengming, koolkao, and lizthegrey. willakone specifically observed that two projections suffice; this construction establishes one projection of one fixed template after a graph transformation. The latest thread was checked before publication; its newer informal encoding remarks are also credited to lizthegrey.

Bitmask, tuple, and `threeCol` semantic helpers are reused from hbdaniels' work via [L_lib_25496.lean](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_lib_25496.lean), Git blob `e667a2dd7e426cfa51a4614d722f51c456f306ac`. Adaptations include standalone imports, the `Projection` namespace, an explicit computable graph-mask constructor, and the new template/reduction proofs. The exact UniformTemplate definition blob is `1159d5f0998e4a3c9221cd95d7ef1aada4350f44a8b9b5fa6f2f9553b214e9e8`.

Distributed under the repository's [Apache-2.0 license](../LICENSE), preserving upstream credit. See [NOTICE.md](NOTICE.md).
