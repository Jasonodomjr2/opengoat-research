# A one-page proof of Ermelinda DeLaViña’s induced-path theorem

**Theorem and original proof by Professor Ermelinda DeLaViña, University of Houston–Downtown.** Jason Odom directed OpenAI’s Codex to look for a shorter proof of her Theorem 3 and formalize the alternative argument in Lean. The result implies Graffiti.pc Conjecture 136. DeLaViña’s original manuscript describes the AI assistance used in her own proof. [Original manuscript](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowii-136.pdf) · [One-page alternative proof (PDF)](Conjecture_136_Short_Proof.pdf)

Let a finite, simple, connected graph contain a cycle of shortest length *g*. If all vertices farthest from a particular center are leaves, the graph has an induced path on at least *g* + 1 vertices. “Induced” means no edge joins nonconsecutive vertices of the path.

## How the proof gets shorter

Both arguments use the bound *g* ≤ 2*r* − 1, where *r* is the radius. The one-page proof handles all *g* ≥ 5 by the same construction on a shortest cycle. In particular, it works directly at equality. This removes the original argument’s classification of the outer branches and its separate lemma for graphs with just one cycle. The cycle construction reuses attachment observations also present in the earlier formalization.

| Step in the note | Lean declaration |
| --- | --- |
| A non-tree edge on the cycle forces the radius bound | [shortRadiusBound](../WOW136/ShortCycle.lean) |
| For girth 3 or 4, extend a shortest path through a leaf | [leaf_path](../WOW136/RootDistances.lean) |
| An outside vertex has at most one cycle neighbor, and a vertex two steps away gives a long induced path | [Ring.unique_attachment](../WOW136/CyclePaths.lean) · [Ring.dominates_of_no_path](../WOW136/Attachments.lean) |
| A farthest cycle position must carry an attachment | [Ring.antipodalMarks](../WOW136/LowerGirth.lean) |
| Extend both ends of the complementary arc, handling the pentagon with a leaf | [long_path_large_girth](../WOW136/LowerGirth.lean) |
| Combine all girths and obtain DeLaViña’s theorem and Conjecture 136 | [shortTheorem3](../WOW136/ShortCycle.lean) · [mathlib statements](../WOW136/ShortProof.lean) |

## Reproduce the verification

From the repository root, with elan installed, run

```sh
cd written-on-the-wall/136
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Girth Mathlib.Combinatorics.SimpleGraph.Diam Mathlib.Combinatorics.SimpleGraph.ConcreteColorings Mathlib.Algebra.Order.Field.Rat
lake build WOW136.ShortAudit
lake build
lake env lean WOW136/Audit.lean
```

The project pins Lean 4.24.0 and its mathlib revision. The [short-proof audit](../WOW136/ShortAudit.lean) checks all five public conclusions against Lean’s standard axioms and checks that the short proof can be built without importing the original theorem, the unicyclic lemma, or the classification of the outer branches. The [comparison audit](../WOW136/Audit.lean) checks that both proofs have the same five statements, including the rational inequality and its stronger single-center version.
