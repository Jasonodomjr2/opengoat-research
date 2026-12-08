# The MOD3 two-reader bound reaches 2n − 1

For every n ≥ 5 and every residue modulo three, a binary circuit testing whether the number of true inputs has that residue needs **at least 2n − 1 gates**. Any of the 16 two-input Boolean operations is allowed. The result holds even with a free final output complement. The house model allows unrestricted reuse of wires and interprets a forward or missing reference as false.

[Download the complete Lean project](OpenGoat_MOD3_Restriction_Bound.zip)

## How the extra gate is obtained

Koolkao's earlier argument proved 2n − 2 for n ≥ 4 by selecting the value of a twice-read input. Their two SAT programs also gave four-input sizes of 7, 6, 7 in shift order. In residue order those numbers are 7, 7, 6. The new finite lower-bound check rules out six gates for residue zero. Complementing every input of the four-input truth table gives the same calculation for residue one, since a weight w becomes 4 − w. The formal certificate covers circuits with up to six gates, including signed output, repeated operands, constants and output taken from an earlier wire.

At five inputs, fixing the twice-read input to false preserves the required residue. Fixing it to true subtracts one modulo three. For every starting residue, at least one of the two resulting residues is zero or one. Thus at least seven gates remain and at least two were eliminated. From five inputs onward each additional input contributes two gates to the uniform bound.

## What the restriction rule can certify

Let F(r) be the current lower bound at residue r. The single-input argument using exactly the two guaranteed eliminated gates updates F to the function r ↦ 2 + max(F(r), F(r−1)). From a uniform six at four inputs it gives exactly 2n − 2. From (7,7,6) it gives exactly 2n − 1 at every n ≥ 5.

No sound set of four-input lower bounds can give this same update a better starting point. An explicit six-gate circuit computes residue two at four inputs. An explicit nine-gate circuit computes residue one at five inputs. Restricting it to either fixed bit produces circuits of at most seven gates for four-input residues zero and one. Thus even the best four-input base cannot drive this rule above 2n − 1. The five-input network also attains the proved lower bound at residue one (koolkao's shift two).

The ceiling applies to that update and that starting arity. A stronger base at five or more inputs, a restriction that guarantees additional eliminations, or an argument using extra circuit structure can improve it.

## Lean entry points

All the public statements below are in the namespace `OpenGoat.ModThree`.

| Declaration | Statement |
| --- | --- |
| `shrinkBit` | Either choice of the fixed bit produces the corresponding smaller residue circuit and saves at least two gates. |
| `hardFour` | Four-input residues zero and one require at least seven gates. |
| `count_mod_three_floor_five` | OpenGoat's `HasBinarySize`, with `List.count true` and optional output XOR, implies the bound 2n − 1 for n ≥ 5. |
| `shifted_floor` | Same finite-set and shift convention as koolkao’s posted statement, with conclusion 2n ≤ s + 1. |
| `exact_five_one` | Five-input residue one has minimum circuit size nine. |
| `nineGate_correct`, `nineGate_size` | A concrete five-input residue-one circuit is correct and contains nine gates. |
| `all_four_bases_ceiling` | Every sound four-input starting profile stays at or below 2n − 1 under the two-gate update. |

## Checking the finite search

Each four-input signal is a 16-bit truth table. The checker enumerates up to four initial gates modulo output polarity and detects whether two remaining gates can finish the circuit. For a fixed pair of operands, a required output is possible exactly when their joint bits separate every required zero from every required one. For a two-gate finish, fixing the old input to the final gate yields two unary slices. Each slice is constant, identity, or complement. This gives the masked and XOR checks in `lastTwo`. The Lean completeness proof shows that any successful circuit in the original model is accepted. The checked result of the finite computation is false.

The finite decision uses Lean's native evaluator, which adds the Lean compiler to the trusted base. The bit-vector lemmas also use Lean's `bv_decide`. The recurrence ceiling and the nine-gate network are checked separately from this exhaustive calculation. See `Verification.txt` for the actual axiom reports.

Use the included Lean 4.36.0 toolchain and pinned mathlib revision. On Linux, run these commands from this directory.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Set.Card Mathlib.Computability.Language Mathlib.Algebra.Polynomial.Eval.Defs Mathlib.Computability.TuringMachine.Computable
lake env bash verify.sh
```

The script rebuilds the supplied OpenGoat definitions and every proof file from source. The public model is pinned to OpenGoat revision `4db4bf951404b36631eab8311508cfb712268273`. This is a local verification against that model.

## Credits and scope

Koolkao published the earlier induction and reported the numerical four- and five-input cases. The two-reader lemma used here was previously published by Jasonodomjr2. The nine-gate network is transcribed from Kulikov, Pechenev and Slezkin's circuit database and rechecked on all 32 inputs. Their MFCS 2022 paper, Table 1, gives the corresponding small-case computations. Stronger asymptotic MOD3 lower bounds are classical. This contribution connects a finite base directly to the OpenGoat circuit model and identifies the exact limit of the resulting induction.

- [Koolkao's bound and finite-size observations](https://github.com/open-goat/pequalnp-proofs/discussions/222548#discussioncomment-20225270)
- [Previously published two-reader proof](https://github.com/Jasonodomjr2/opengoat-research/blob/73bf712e46f319d427618481f3319bce8b92d751/ModThree.lean)
- [OpenGoat circuit definitions](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Defs/BinaryCircuit.lean)
- [Nine-gate circuit, fixed revision](https://github.com/alexanderskulikov/circuit_improvement/blob/451e420f3985403d6d0a520f42f4d12cedbf1495/circuits/mod3/mod3_5_1_size9.ckt)
- [SAT-Based Circuit Local Improvement, Table 1](https://doi.org/10.4230/LIPIcs.MFCS.2022.67)
- [On the Limits of Gate Elimination, introduction](https://doi.org/10.4230/LIPIcs.MFCS.2016.46)
