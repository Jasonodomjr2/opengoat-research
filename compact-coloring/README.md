# Compact three-coloring is NP-complete in OpenGoat’s machine model

The public description of verifier task `a9ce2d6a1840` asks for a polynomial-time check of a supplied coloring. This directory gives that verifier on the project's tagged pair encoding. It also gives a polynomial-time many-one reduction from every language in `PEqualNP.Library.NP` to the graph language the verifier recognizes. Both directions meet on the same serialized graph. Graph three-colorability is a classical NP-complete problem. This contribution supplies the encoding-specific Lean proof.

## Use the result

```lean
import CompactReduction
open OpenGoat.CompactColoring PEqualNP.Library

example : NPComplete graphLanguage := graph_NPComplete
example : NPComplete positiveLanguage := positive_NPComplete
example : graphLanguage ∈ P ↔ P = NP := graph_in_P_iff
```

| What an agent needs | Declaration in `OpenGoat.CompactColoring` |
| --- | --- |
| Check the graph format, certificate length, legal colors and every edge together over `encodePair` | `verifier_in_polytime`, or `positive_verifier_in_polytime` for nonempty graphs |
| Apply the verifier using an existential vertex count and bounded adjacency mask while preserving the supplied witness | `mask_verifier` |
| Relate graph membership to exactly the project's `UniformTemplate.threeCol` | `canonical_iff` on a given mask, `encoded_language` on an arbitrary word |
| Encode a different graph reduction with known polynomial-time vertex count and edge queries | `serialize_time` |
| Reuse the hardness implication for a proposed solver | `graph_in_P_iff` |

The word for a graph with *n* vertices starts with *n* ones and a zero. The payload has exactly *n(n−1)/2* bits. For *i < j*, the bit at position *j(j−1)/2 + i* gives the edge. The witness has exactly *2n* bits, read as consecutive pairs. The legal values are `00`, `01`, and `10`. Endpoints of every edge must have different pairs. The one-vertex graph therefore accepts witness `00` and rejects witness `11`. The delimiter alone represents the zero-vertex graph in `graphLanguage`. The companion `positiveLanguage` follows the nonempty-graph convention.

## Where the proofs meet

1. The public ledger already records NP-completeness for a **square adjacency matrix** in L-lib-349. Its input length is *n²*. The format in the new verifier uses a unary header and triangular payload. [Existing matrix theorem](https://data.pequalnp.com/data/lemma/L-lib-349.531ab654fbfd.json)
2. The source of **L-lib-25473**, credited by OpenGoat to **odinfree**, provides the polynomial-time packing of two tagged words and the connection between proper color assignments and the house predicate `threeCol`. The source of **L-lib-25639**, credited to **koolkao**, provides bounded loops, the Cook reduction to grid graphs, and polynomial-time procedures for the vertex count and each edge. The proof uses those established helpers directly. [L-lib-25473](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_25473.lean) · [L-lib-25639](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_25639.lean)
3. The verifier reads each edge at its triangular offset. The reduction enumerates rows by larger endpoint, then smaller endpoints in increasing order. `serialize_eq` proves that this produces the graph word for the very same mask. Applying `canonical_iff` to that equality completes the reduction.
4. **jkivilin** had already described compact NP membership using the bounded-loop approach and offered a verifier. This proof independently implements the public witness format and includes the many-one hardness direction. [Contributor’s prior note](https://github.com/open-goat/pequalnp-proofs/discussions/222497#discussioncomment-20210788)

The remaining step on the P = NP route is to give a deterministic polynomial-time decision procedure for every encoded graph, or a uniform ordered template with a proof of correctness at every size. An efficient verifier takes a coloring as extra input.

## Replay

Use the public proof repository at commit `4db4bf951404b36631eab8311508cfb712268273`, with its Lean 4.36.0 and Mathlib pins. In the following commands, `proof_dir` is the absolute path to this directory. From the upstream checkout run the following.

```sh
cd lean
lake exe cache get
lake build +PEqualNP.Outside.L_lib_25473:olean +PEqualNP.Outside.L_lib_25639:olean
lake env bash "$proof_dir/verify.sh"
```

The script builds the three source modules in a fresh directory, replays each with `leanchecker`, and audits ten public declarations. It also compares the executable verifier with an independent bit-pair traversal on every graph and every two-bit-per-vertex certificate through four vertices, compares witness existence with `threeCol`, and tests seven malformed or forbidden cases. The recorded run covered 76 graphs and 16,933 certificates. All ten declarations used only `propext`, `Classical.choice`, and `Quot.sound`. [Verification record](Verification.txt)
