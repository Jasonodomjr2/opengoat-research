# Partial results on induced paths in Written on the Wall II, Conjecture 133

Jason Odom · AI-assisted research with OpenAI Codex · December 8, 2026

## 1. What follows for the conjecture

Ermelinda DeLaViña’s Graffiti.pc collection lists Conjecture 133 as open. Let G be a finite connected simple graph on at least two vertices. Write p for the number of vertices in a longest induced path, r for the radius, and λ(v) for the largest number of mutually nonadjacent neighbors of v. Set k = ⌊average λ⌋. An induced path has no edges between nonconsecutive vertices. A forbidden cycle may have chords.

When G contains a four-cycle, the target p ≥ r + 1 follows by taking a shortest path between two farthest vertices. In a graph without a four-cycle the target is p ≥ r + k. Erdős, Saks and Sós proved p ≥ 2r − 1, which settles r ≥ k + 1. The work below concerns the remaining range.

| Hypotheses in a graph without a four-cycle | Conclusion |
| --- | --- |
| k ≤ 5, any radius | p ≥ r + k |
| k = 6, r ≠ 6 | p ≥ r + 6 |
| k = r = 6 | p ≥ 11. The target is 12. |
| k = r = 6, no odd cycle of length ≤ 11 | p ≥ 12. This includes every bipartite graph in this case. |
| No cycles of lengths 5, 6 or 7, any k | p ≥ r + k. Triangles are allowed. |

At average λ at least six, the density alone forces ten vertices. Radius at least five forces eleven. The first unresolved parameter pair is therefore (k, r) = (6, 6). The classical radius bound already gives eleven at this pair. The eleven-vertex result at radius five improves on that classical guarantee of nine.

**A size consequence.** The collected results imply the conjecture for every graph on at most 41 vertices. Here is the counting argument. Let ℓ = average λ, let T be the number of triangles, set τ = 3T/n, and let F count ordered pairs at distance at least three. In a four-cycle-free graph two distinct vertices share at most one neighbor. Counting ordered pairs at distances one and two gives n − 1 = ℓ² + (2ℓ − 2)τ + τ² + Var(degree) + F/n. Each vertex has someone in every distance layer through r. Hence n ≥ 1 + k² + max(0, r − 2).

For k ≥ 7 this gives n ≥ 50. At k = r = 6 it gives n ≥ 41. Equality at 41 would force every degree to be six, τ = 0 and exactly four vertices at distance at least three from each vertex. The distance layers three through six from any root would then be singletons. The vertex in layer five could have neighbors only in layers four and six, at most two in total. This contradicts degree six. This corollary combines the written counting identity with the parameter results above.

## 2. Why six independent neighbors suffice at radius five

**Keep the density.** A vertex neighborhood in a four-cycle-free graph consists of disjoint edges and isolated vertices. Thus λ(v) = d(v) − t(v), where t(v) counts triangles through v. If L = Σ λ(v), then L = 2|E| − 3T. Deleting v costs exactly 2λ(v) − t(v). Starting at L ≥ 6n, repeatedly remove a vertex with λ ≤ 3. The density inequality survives each deletion, and a singleton would violate it. The resulting induced subgraph H has λ at least four everywhere and at least six somewhere.

**Find ten vertices.** Start at a vertex of H with six independent neighbors. A specified earlier vertex can block at most one member of an independent set of neighbors of a path endpoint. Otherwise a four-cycle results, or two members of the independent set are adjacent. This gives a finite way to check all attachments of a new neighbor to the existing path. The checked construction preserves the distinguished vertex through the nine-vertex stage and produces an induced ten-vertex path in H.

**Use the radius once.** Number this path from 0 to 9. If r ≥ 5, some vertex z is exactly five edges from vertex 4 in G. If z is on the path, it must be vertex 9. The last half of the path is then a shortest path, and the endpoint lemma extends it. Otherwise connect z to the path by a shortest route. Only the first vertex off the path can touch it. The contact positions either give eleven vertices immediately, violate a distance or four-cycle constraint, or belong to one of 259 residual cases. In each remaining case Lean checks a reroute or a contradiction. The theorem applies even when triangles and five-cycles occur.

**What Lean establishes.** The density hypothesis, graph reduction, coverage of the case split, and final eleven-vertex conclusion are formalized end to end in group 07. The C++ programs generate proposed certificates. Lean checks them, with native evaluation for the finite checks. The human proof uses those finite lemmas. The earlier k ≤ 5 classification also uses written graph reductions and published structural theorems. Its included Lean files verify the indicated finite certificates and supporting lemmas. The classical radius inequality is an external input to the combined classification.

**Earlier steps retained.** At average λ at least five, eight vertices are forced at any radius and nine at radius at least four. At radius exactly five, average λ greater than two already forces ten vertices. Every dominating set has at least k vertices, and a dominating induced six-cycle forces k ≤ 4. Groups 01–06 contain the arguments, including the structural contributions of van ’t Hof and Paulusma, Chen, Wu and Xu, and Camby and Schaudt. The foundational note also credits Haoyu Chen’s overlapping small-radius work.

## 3. Results for arbitrarily large k

Throughout this section k ≥ 6 and there are no four-cycles. In the bounds below k can be any integer at most the average neighborhood independence. A theta(2,4,4) consists of three internally disjoint paths between the same two vertices, of edge lengths 2, 4 and 4. Extra edges are allowed.

| Additional hypothesis | Guaranteed path order |
| --- | --- |
| Bipartite | At least max(r + k − 2, k + 4) |
| Bipartite, with no theta(2,4,4) | r + k |
| Bipartite, minimum degree ≥ ⌈k/2⌉ + 1 | r + k |
| Bipartite, k ≥ 22, all degrees on one side ≤ ⌊k/2⌋ + 1 | 2k + 1, giving r + k with the classical radius bound |
| No five-cycle, k even | r + k − 2 |
| No five-cycle or theta(2,4,4), k even | r + k |
| No five-cycle or eight-cycle | r + k for even k, r + k − 1 for odd k |

The two length-four arms of a theta(2,4,4) form an eight-cycle. Hence the bipartite theta-free result also covers graphs without an eight-cycle. At average at least six, excluding odd cycles of length at most eleven forces twelve vertices independently of the radius. One proof passes to the bipartite double cover. Any identified pair of vertices or extra edge in the projection of the induced path would create a short odd closed walk.

**How the uniform estimates work.** Retain an induced subgraph with enough independent neighbors at every vertex. Start with a shortest path to one of its vertices and grow an induced path inside the subgraph. Distances limit which earlier vertices can block an extension. In a bipartite graph, parity further restricts contacts. Three suitably spaced contacts force the theta configuration. Extensions at both ends can also work when this configuration is present.

**A version allowing odd cycles.** Suppose x and z in an induced subgraph H are at distance D ≥ 2 in G. If every vertex of H has at least ⌊k/2⌋ + 3 + max(0, k + 1 − D) independent neighbors in H, there is an induced path of order D + k in G. In particular, at r = k the full bound holds if every vertex of G has at least ⌊k/2⌋ + 4 independent neighbors. An average bound alone does not supply this minimum. Groups 08–10 give the proofs, the two-ended and unequal-degree criteria, and explicit examples illustrating their limits.

## 4. Where local rerouting fails

A qualifying graph at k = r = 6 contains an induced eleven-vertex path B for which every induced twelve-vertex path retains at most seven vertices of B. Another starting path A passes through a vertex with eleven independent neighbors in the dense core, yet every twelve-vertex path retains at most eight vertices of A. Both upper bounds are attained.

**Construction.** Identify one vertex from each of three graphs: the 19-vertex Robertson graph, the incidence graph of 49 points and 49 nonvertical lines over the field with seven elements, and a twelve-cycle. The resulting graph has 127 vertices and 393 edges. It is triangle-free and four-cycle-free, contains a five-cycle, and has radius six and diameter ten. Its average neighborhood independence equals its average degree, 786/127.

Both starting paths lie in the Robertson piece. A simple path that also visits the outside must use the shared vertex at one end of its segment inside the piece. An induced path wholly inside can use eleven vertices, but a segment ending at the shared vertex can use at most nine. Checking the two starting paths gives the sharper overlaps eight and seven. The incidence piece, meanwhile, contains an induced path on 27 vertices. Alternate between its seven horizontal lines and seven lines of slope one, inserting each successive intersection. Each inserted point lies on just those two of the selected lines.

**What remains.** This example rules out any universal repair that keeps eight vertices of an arbitrary eleven-vertex path. A different choice of starting path succeeds in the same graph. To establish the unrestricted radius-six case, one must still force twelve vertices in every qualifying graph, or exhibit a qualifying graph whose longest induced path has only eleven. For k ≥ 7, cases with r ≤ k remain beyond the hypotheses on page 3.

**Reproducibility and credit.** Group 11 formalizes the metric, neighborhood independence, induced paths, overlap bounds for every twelve-vertex path, and the 27-vertex construction. The certificate searches use Lean 4.24.0; the archive pins Mathlib and includes a single replay command. This is an AI-assisted research note on DeLaViña’s conjecture. It makes no claim of priority or independent peer review.

**Sources.** E. DeLaViña, Written on the Wall II, Conjecture 133 (2005). Formal Conjectures, GraphConjecture133, for the floor convention. P. Erdős, M. Saks and V. T. Sós, “Maximum induced trees in graphs” (1986), Theorem 2.2. Full references and links accompany the proofs.
