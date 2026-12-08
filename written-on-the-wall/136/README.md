# A Lean verification of Ermelinda DeLaViña’s proof of Conjecture 136

**Mathematical proof by Ermelinda DeLaViña.** This project checks the graph inequality in her October 28, 2026 manuscript *An induced path bound in terms of girth and the degrees on radial circles*. It is an independent Lean 4 formalization prepared by Codex at Jason Odom’s direction. DeLaViña describes the contributions to her original manuscript in its acknowledgments. [Manuscript](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowii-136.pdf) · [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

A [separate one-page proof and Lean verification](short-proof/) gives a shorter argument for DeLaViña’s theorem.

## The result

For every finite, simple, connected graph containing a cycle, let $g$ be the length of a shortest cycle. Take every center of the graph, collect the vertices at distance equal to the radius from that center, and let $D$ be the largest **ambient graph degree** among all vertices collected. Then the number of vertices in a longest induced path is at least $(g+1)/D$.

The Lean theorem uses mathlib’s `SimpleGraph.girth`, `SimpleGraph.dist`, `SimpleGraph.radius`, `SimpleGraph.center`, and `SimpleGraph.degree`. An induced path with *n* vertices is a graph embedding of `pathGraph n`. An embedding reflects adjacency, ruling out edges between nonconsecutive path vertices.

| Declaration | What Lean checks |
| --- | --- |
| `WOW136.conjecture136_rational` | Conjecture 136 with rational division and the union of all radial circles |
| `WOW136.conjecture136` | The same bound in cross-multiplied natural numbers |
| `WOW136.singleCenter` | The stronger bound using the maximum degree on any specified center’s radial circle |
| `WOW136.leafCircle` | Theorem 3. If the chosen center’s entire radial circle consists of leaves, the graph contains an induced path on $g+1$ vertices |
| `WOW136.corollary5` | Under the same leaf assumption, if $g=2r-1$, the graph contains an induced path on $2r$ vertices |

The public statements and the conversions between indexed vertex sequences, mathlib walks, and induced graph embeddings are in [Statement.lean](WOW136/Statement.lean) and the [shared mathlib interface](WOW136/Interface.lean).

## How the verification follows the paper

- **Section 2, Lemma 6.** The proof checks the long-path construction in the odd unicyclic case. A vertex more than one step from the cycle supplies a path extension. Otherwise, the radius forces attachment vertices around the cycle, including a pair two steps apart. The complementary arc and their two neighbors give the required path. The code expresses the case split by contraposition. [Attachments.lean](WOW136/Attachments.lean) · [Unicyclic.lean](WOW136/Unicyclic.lean)
- **Section 3, preliminary bound and Case B.** Lean checks that a leaf-only outer layer forces $g\leq 2r-1$. In the radius-two case, a shortest path from the neighbor of a leaf extends through the leaf to give the four required vertices. [RootDistances.lean](WOW136/RootDistances.lean)
- **Section 3, Case C.** The formal proof checks uniqueness of breadth-first predecessors, the levels and branches of all non-tree edges, the long induced path produced by a missing edge, and the alternative in which the graph has just one cycle-closing edge. It finishes this branch with Lemma 6. [BreadthFirst.lean](WOW136/BreadthFirst.lean) · [TerminalLayer.lean](WOW136/TerminalLayer.lean) · [Manuscript.lean](WOW136/Manuscript.lean)
- **Section 3, Case A.** The manuscript invokes the Erdős–Saks–Sós induced-path theorem. `manuscriptWithInducedPathTheorem` checks that derivation with precisely the cited bound as a hypothesis. For the unconditional public theorem, `lowGirthCase` proves the particular implication directly from graph distances and a shortest cycle. This avoids importing the classical theorem as an axiom. [LowerGirth.lean](WOW136/LowerGirth.lean) · [Original induced-path theorem, Theorem 2.2](https://www.renyi.hu/~p_erdos/1986-08.pdf)
- **Section 4, Corollary 4.** Deleting one vertex from a shortest cycle gives the bound when the radial degree is at least two. Connectivity makes the remaining degree-one case exactly the leaf-circle theorem. Taking the maximum over centers gives Conjecture 136. [Paths.lean](WOW136/Paths.lean) · [Statement.lean](WOW136/Statement.lean)

## Reproduce the check

With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The project pins Lean 4.24.0, mathlib, and its transitive dependencies.

```sh
cd written-on-the-wall/136
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Girth Mathlib.Combinatorics.SimpleGraph.Diam Mathlib.Combinatorics.SimpleGraph.ConcreteColorings Mathlib.Algebra.Order.Field.Rat
lake build
lake env lean WOW136/Audit.lean
```

The audit checks that the conjecture, its rational form, the leaf-circle theorem and Corollary 5 use only Lean’s standard `propext`, `Classical.choice` and `Quot.sound` axioms. It fails if the reported dependencies change. [Audit.lean](WOW136/Audit.lean)
