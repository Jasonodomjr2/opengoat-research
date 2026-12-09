# Proofs for Written on the Wall II, Conjecture 133

Jason Odom with OpenAI Codex. Read [the collected note](Results.md) for the collected findings and the open cases. The subdirectories retain supporting arguments from individual stages. Where one of those notes names a “next” or “remaining” case, that description refers to that stage.

[Download the complete source archive](Conjecture_133_Collected_Proofs.zip) · [Read the eleven-vertex theorem in Lean](Eleven.lean) · [Read the sharp rerouting result in Lean](Reroute.lean)

## Reproduce

Use Lean 4.24.0, Python 3.10 or later and a C++20 compiler. The root Lake configuration pins Mathlib at f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Run these commands in the unpacked directory.

    lake update
    lake exe cache get
    lake env python3 check.py

To replay only the density-six eleven-vertex theorem and the rerouting example, use the following command after installing the dependencies.

    lake env python3 check.py 07 11

Group 07 generates its witnesses from source. Group 05 regenerates sixteen witness files from compact branch tables, checks their SHA-256 hashes against the original certificates, and passes each to Lean. Groups are independent to allow local modules with similar names. Native finite certificates rely on Lean's native evaluator. Classical structural theorems and the written reductions listed below remain inputs to the combined classification.

| Group | What to read | Scope of the check |
| --- | --- | --- |
| 01 Foundations | Proof.md | Counting identity, small k, and the exclusion of cycles of lengths 4–7. Written reductions, with Lean checks for endpoint lemmas and 531 finite obstructions. An optional Python experiment checks 25,184 labeled instances. |
| 02 Domination | Conjecture_133_Dominating_Sets.md | Dominating-set bound and the dominating six-cycle bound. Written counting and Lean checks of masks and arithmetic. |
| 03 Eight vertices | Conjecture_133_Eight_Vertex_Path.md | Density five implies eight vertices. Written reduction, Lean finite certificate and order exclusions. |
| 04 Nine vertices in a core | Conjecture_133_Proof_Route.md | A sufficient internal-distance condition. Written reduction and Lean certificate. |
| 05 Density five, radius four | Conjecture_133_Radius_Four.md | Nine vertices at radius at least four. Written reduction and 16 Lean-checked certificates. |
| 06 Density five, radius five | Conjecture_133_Radius_Five.md | Average greater than two suffices at radius five. Written structural proof and Lean checks of the enumerated obstructions. |
| 07 Density six | README.md, Main.lean, Eleven.lean | Ten vertices without a radius restriction and eleven at radius at least five. End-to-end Lean proofs. The unified generator replaces the earlier separate nine-, ten- and eleven-vertex certificate bundles. |
| 08 Uniform bounds | Conjecture_133_Uniform_Bounds.md, Consequences.lean | Arbitrary-k estimates, a bipartite double-cover argument and twelve vertices under the short-odd-cycle exclusion. |
| 09 Theta configurations | README.md, ThetaBipartite.lean, ThetaEven.lean | Full bounds from excluding a theta(2,4,4), and a 14-vertex example limiting a local rule. |
| 10 Two-ended paths | README.md, SmallRadius.lean, General.lean, CappedSide.lean | Distance, minimum-degree and one-side degree-cap theorems. The README also gives the compact-core family and its 381-vertex instance. |
| 11 Rerouting limit | README.md, Graph.lean, Reroute.lean | A 127-vertex graph, sharp overlaps, and a 27-vertex induced path. Lean also checks the graph parameters. An independent Python classification covers all 24 starting paths in the Robertson piece up to reversal. |

The order-41 consequence is proved in the collected note from the written counting identity and the parameter classification. It has no separate end-to-end Lean proof. The incomplete searches for radius six furnish no universal theorem and are excluded from the proof archive.
