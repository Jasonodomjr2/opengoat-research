# Partial results on Written on the Wall II, Conjecture 133

**The full conjecture remains open.** This note proves three cases of Conjecture 133 from Ermelinda DeLaViña’s *Written on the Wall II* collection. For a finite connected simple graph on at least two vertices, let λ(v) be the largest number of mutually nonadjacent neighbors of vertex v, and let k be the average of λ(v) over all vertices, rounded down. The conjecture gives a lower bound on the number of vertices of a longest induced path.

The bound holds for every graph satisfying any one of these conditions:

- The graph has at most **27 vertices**.
- **k ≤ 4**, for graphs of any order.
- The graph has **no cycle of length 4, 5, 6, or 7**. Triangles are allowed.

The first parameter pair left open by this note is **k = 5 and radius 3**. In this case, a graph without a four-cycle must contain an induced path on eight vertices for the conjecture to hold. The note gives further necessary conditions for a counterexample and credits the earlier results used in the proof.

[Read the proof note (PDF)](Conjecture_133_Research_Note.pdf) · [Read the proof on GitHub](Proof.md) · [Original conjecture collection](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## What Lean verifies

[CycleCases.lean](CycleCases.lean) checks 531 explicit forbidden configurations used in the radius-four argument. [Endpoint.lean](Endpoint.lean) verifies the cycle-length and endpoint-spacing lemmas and the final arithmetic. The proof note supplies the graph reductions, global counting arguments, and applications of published structure theorems. An end-to-end formalization of the partial theorem remains open.

From this directory, run both files with Lean 4.24.0 and its standard library.

```sh
lean Endpoint.lean
lean CycleCases.lean
```

The optional Python scripts use Python 3.10 or later and its standard library. The first regenerates the Lean witnesses. The second independently checks the required path in 25,184 labeled graph instances. The instance counts are in [graph-results.txt](graph-results.txt).

```sh
python3 make_certificate.py
python3 check_graphs.py
```
