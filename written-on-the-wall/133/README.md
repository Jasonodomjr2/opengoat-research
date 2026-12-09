# Written on the Wall II, Conjecture 133

**Partial results.** For Ermelinda DeLaViña’s Graffiti.pc conjecture, the collected arguments establish every radius through density parameter **k = 5**. At **k = 6**, only radius **six** remains unresolved in general. Eleven vertices are guaranteed there. The conjecture asks for twelve, and the bipartite case has all twelve.

[Four-page research note (PDF)](Conjecture_133_Collected_Results.pdf) · [Read the note on GitHub](Results.md) · [Proof guide](Proof-Guide.md) · [Download proofs and generators (ZIP)](Conjecture_133_Collected_Proofs.zip)

For each vertex, take the maximum size of a set of mutually nonadjacent neighbors. Average those numbers and round down to get k. In a connected graph with no four-cycle, the target is an induced path on at least the radius plus k vertices.

- **Density six.** Average neighborhood independence at least six forces ten vertices at any radius and eleven at radius at least five. Triangles and five-cycles are allowed. The latter theorem is checked from its graph hypotheses through its conclusion in Lean.
- **Unbounded parameters.** Among other cases, the full bound holds for every bipartite four-cycle-free graph with k ≥ 6 that excludes a theta(2,4,4). This configuration consists of three internally disjoint paths with common endpoints and lengths 2, 4 and 4.
- **A limit on local repairs.** A qualifying 127-vertex graph contains an eleven-vertex induced path from which any twelve-vertex induced path can retain at most seven vertices. That limit is exact. A different part of the graph contains an induced path on 27 vertices.
- **Finite orders.** Combining the parameter results with an elementary layer count proves the conjecture for graphs on at most 41 vertices. The count is given in the research note.

The full conjecture remains open. The note identifies the results proved end to end in Lean, the small-parameter arguments that use written reductions and checked certificates, and the classical radius theorem used in the classification. The archive contains the detailed proofs, examples and verification instructions for eleven groups of results.

Jason Odom · AI-assisted research with OpenAI Codex · December 8, 2026

[DeLaViña’s original conjecture](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=77) · [Formal statement](https://firsching.ch/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture133/) · [Earlier foundational note](Proof.md)
