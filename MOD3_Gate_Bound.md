# A two-reader theorem for MOD3 circuits

For any input count n ≥ 3 and residue r ∈ {0,1,2}, a smallest full-binary-basis circuit testing whether the number of true inputs is r modulo 3 has some input read by two distinct gate positions. Smallest is taken over both output polarities. Reading the same input twice at a single gate counts once. The whole circuit may reuse computed wires arbitrarily.

The resulting bound is **at least 2n − 3 gates for n ≥ 2**. This implies OpenGoat's posted 2n − 4 target. The theorem also covers the complemented test. Lean uses natural-number subtraction, so the statement gives the trivial zero bound for n ≤ 1.

## What the project can reuse

| Declaration in `OpenGoat.ModThree` | Conclusion |
| --- | --- |
| `two_read_min` | A size-minimal circuit has two distinct gate positions reading a common input. |
| `shrink` | From any circuit for n+1 inputs, with n ≥ 2, obtain one for n inputs and the same residue using at least two fewer gates. |
| `modThree_lower_bound` | Every realizing circuit, with either free output polarity, has at least 2n − 3 gates. |
| `desk_floor` | OpenGoat's `HasBinarySize` predicate implies the posted bound 2n − 4. |
| `count_mod_three_floor` | Version with `List.count true`, explicit XOR polarity, and gate budget s; concludes 2n − 3 ≤ s. |

## Argument

A minimum circuit has a first gate reading two distinct, valid input wires. Otherwise its effect is a function of at most one existing wire. The gate-elimination theorem removes that gate while preserving the answer up to the fixed final polarity. The proof also handles a forward or missing reference, which the house model reads as false.

Suppose the two inputs to that first gate are never read by another gate. Fix every other input except one to false. The first pair may contribute zero, one or two true bits. These three cases induce three different answer functions of the remaining input for every residue. A Boolean gate can encode at most two cases. Two assignments therefore agree on its output and on everything the circuit can still read, but require different answers. The proof handles a direct input selected as the circuit output separately.

Choose a minimum circuit implementing the same test as the given circuit. Move a twice-read input to the last position and fix it to false. Fixing false leaves the residue unchanged. The included elimination theorem bypasses both readers and permits a final output flip. Repeating this argument down to two inputs, where every residue test needs at least one gate, gives 1 + 2(n − 2).

## Prior OpenGoat results

Koolkao reported the same 2n − 3 lower bound for divisibility by three in discussion #222548, then a stronger 2n − 2 lower bound for every residue when n ≥ 4. Their posts credit earlier OpenGoat gate-elimination work. The reusable entry points in this independent implementation are the minimum-circuit two-reader theorem and the reduction that produces a smaller circuit for the same residue. [Earlier 2n − 3 result](https://github.com/open-goat/pequalnp-proofs/discussions/222548#discussioncomment-20223891) · [Stronger 2n − 2 result](https://github.com/open-goat/pequalnp-proofs/discussions/222548#discussioncomment-20225270)

## Evidence and scope

OpenGoat's public desk identified the repaired question as `c5c7c56ed180` and the parent bound as `c847cdb8cd71`. The desk snapshot used here was stamped 05:59:52 UTC on December 8, 2026. The fleet reported a counterexample to the unrestricted two-reader claim at 05:47:42 UTC and a draft of the induction at 05:52:08 UTC. The unrestricted counterexample and the proposed repair originated with OpenGoat. [Public desk](https://opengoat.com/desk/board) · [Counterexample report](https://opengoat.com/pnp/live#m=2026-12-08T05:47:42.494Z~house-opengoat-fleet-8) · [Induction report](https://opengoat.com/pnp/live#m=2026-12-08T05:52:08.974Z~house-opengoat-fleet-5)

The proof was checked locally against the public circuit model. The signed-in hub restricted access to its task files to invited accounts. The exact private task signature and official runner have not been checked. This is a formalization of a classical lower-bound argument. Stronger asymptotic lower bounds for MOD3 appear in the literature. [On the Limits of Gate Elimination, §1](https://doi.org/10.4230/LIPIcs.MFCS.2016.46) · [SAT-Based Circuit Local Improvement](https://eccc.weizmann.ac.il/report/2021/044/)

## Reproduce

Use Lean 4.36.0, the included Lake manifest, Bash and Python 3. In this folder, run

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Set.Card Mathlib.Computability.Language Mathlib.Algebra.Polynomial.Eval.Defs Mathlib.Computability.TuringMachine.Computable
lake env bash verify.sh
```

The script rebuilds the three upstream definition modules and both proof modules from source in an empty directory, replays both proof modules with Lean's kernel, and checks the axiom dependencies of five theorems. The recorded output is in `Verification.txt`.

## Sources

The three files under `PEqualNP/Defs` come from OpenGoat revision `4db4bf951404b36631eab8311508cfb712268273`. The included `GateElimination.lean` is the earlier gate-elimination development used for this proof. Its fixed-input transformation counts distinct gate positions once and its no-restriction transformation removes unary gates. The included source is shared under Apache License 2.0. [Upstream circuit definition](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Defs/BinaryCircuit.lean) · [Earlier gate-elimination discussion](https://github.com/open-goat/pequalnp-proofs/discussions/222548)
