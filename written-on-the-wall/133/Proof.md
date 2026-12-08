# Partial results on Written on the Wall II, Conjecture 133
Research note for Jason Odom · December 8, 2026

**Result.** The conjecture holds for every graph with k ≤ 4, for every graph with at most 27 vertices, and for every graph having no cycle of length 4, 5, 6 or 7. Triangles are allowed in the last result. The first pair (k, r) left open here is (5, 3). The arguments below use published structural theorems and two finite classifications with explicit Lean-checked certificates.

## The statement and a counting identity
Let G be a finite connected simple graph on n ≥ 2 vertices. Write p for the number of vertices on a longest induced path and r for the radius. An induced path has no edges joining nonconsecutive vertices. Let λ(v) be the largest number of mutually nonadjacent neighbors of v, let ℓ be its average over the vertices, and set k = ⌊ℓ⌋. The formal statement [1] asks for p ≥ r + 1 when there is a four-cycle and p ≥ r + k otherwise. A cycle in a forbidden length may have chords.

A shortest path between two farthest vertices gives p ≥ r + 1. Erdős, Saks and Sós [2, Thm. 2.2] give p ≥ 2r − 1, which settles r ≥ k + 1. We may therefore assume that G has no four-cycle and r ≤ k.

In such a graph, two vertices have at most one common neighbor. The edges among the neighbors of a vertex form a matching. Writing d(v) for its degree and t(v) for its number of incident triangles gives λ(v) = d(v) − t(v). If e and T count edges and triangles, then L(G) = Σ λ(v) = 2e − 3T.

Let d̄ be the average degree, τ = 3T/n, and let F count ordered pairs of vertices at distance at least three. Counting two-edge walks with distinct endpoints gives exactly
> n − 1 = ℓ² + (2ℓ − 2)τ + τ² + Var(d) + F/n.
Indeed, the number of ordered pairs at distance two is Σ d(v)(d(v) − 1) − 6T. Adding the 2e pairs at distance one gives Σ d(v)² − 6T. Now use d̄ = ℓ + τ. Since ℓ ≥ 1 and each vertex sees all distances up to r, this proves n ≥ 1 + k² + max(0, r − 2).

## The cases k ≤ 3
A universal vertex gives a star with a matching among its leaves and L < 2n. For radius two, any square-free graph with no induced five-vertex path is either the five-cycle or a graph whose blocks are edges or triangles. Indeed, an induced five-cycle cannot have a neighbor outside it: one attachment, or two consecutive attachments, gives an induced five-vertex path. Other attachment patterns create a four-cycle. Longer induced cycles already contain this path. With no induced cycle of length at least four, every cycle is a triangle: splitting a longer cycle along a chord eventually produces two triangles sharing an edge unless one of the subcycles already contradicts the assertion. Two triangles sharing an edge form a four-cycle. If there are b edge blocks and t triangle blocks, n = 1 + b + 2t and L = 2b + 3t < 2n. The five-cycle itself has k = 2 and p = 4. This proves the required bounds for r ≤ 2 and k ≤ 3.

A connected square-free graph with no induced six-vertex path and radius at least three is exactly the six-cycle. By van ’t Hof and Paulusma [3], it has a dominating complete bipartite subgraph or a dominating induced six-cycle. A square-free complete bipartite graph is a star, whose center would have eccentricity at most two. On a dominating six-cycle, every exterior vertex must attach to two opposite vertices. Two attachments at cyclic distance two give a four-cycle. Hence there are at most two attachments, and singletons or adjacent pairs extend a five-vertex arc to an induced six-vertex path. If any opposite pair has an attachment, one of the two roots is within distance two of every cycle vertex and every exterior vertex. This again contradicts the radius. The bare six-cycle has k = 2. This settles r = k = 3. Earlier work by Haoyu Chen also treated these small-radius cases [6].

---

## A seven-vertex path forced by density

**Lemma.** Every connected square-free graph with k ≥ 4 contains an induced path on seven vertices.

Assume that the graph has no such path. Put D(G) = 4n − L(G). We prove the stronger bound D(G) ≥ f(n) = min(2n + 2, 10) for every nonempty graph in this hereditary class. The cases up to four vertices follow directly. On four vertices, a square-free graph has at most four edges, and the four-edge case contains a triangle. On at most three vertices the formula for L gives the bound immediately.

Induct on n ≥ 5. The quantity D is additive over components. For a disconnected graph, if one component has order at least four, its contribution is at least ten and all others have positive contribution. Otherwise sum 2nᵢ + 2 over components.

If a clique S separates a connected graph, divide the components of G − S into two nonempty groups and let G₁ and G₂ consist of the respective groups together with S. These are smaller induced graphs. Edges and triangles add with the intersection subtracted, so D(G) = D(G₁) + D(G₂) − D(S). The clique has order at most three. When |S| = 3, both pieces have order at least four and D(S) = 9, giving at least 11. When |S| = 2, each piece contributes at least eight and D(S) = 6, giving at least ten. When |S| = 1, each contributes at least six, one at least eight, and D(S) = 4, again giving at least ten.

For a connected graph without a clique cutset, use Chen, Wu and Xu [4, Thm. 1.3]. Their forbidden gem contains a four-cycle, so their theorem applies. It gives a vertex v whose neighborhood is covered by two cliques, or a clique blowup of the Petersen graph. In the former case λ(v) ≤ 2. Removing v changes L by 2d(v) − 3t(v) = 2λ(v) − t(v) ≤ 4. Thus D(G) ≥ D(G − v) ≥ 10. In a clique blowup, two vertices replacing the same Petersen vertex and representatives of two neighboring classes would form a four-cycle. All classes are singletons. The Petersen graph itself has D = 40 − 30 = 10. This completes the induction and proves the lemma.

Consequently #133 holds for k = 4 and r ≤ 3, and for k = 5 and r ≤ 2. The classical radius bound handles k = 4 and r ≥ 5. Only radius four needs an additional argument to finish k = 4.

## Radius four reduces to two short cycles
Suppose r = 4, k ≥ 4, and G has no induced eight-vertex path. By Camby and Schaudt [5, Thm. 5], G has a connected dominating set inducing an eight-cycle or a graph H with no induced six-vertex path. In the second case r(H) ≥ 3: a vertex reaching H in at most two steps would reach all of G in at most three. The six-cycle argument on the previous page shows H is exactly a six-cycle. In both cases every exterior vertex has a neighbor on the displayed cycle.

The following two cases give a contradiction. The file CycleCases.lean checks all finite obstructions used in them. The lists and adjacency tests are included so the finite steps can be reproduced independently.

---

## The two dominating cycles

**A dominating eight-cycle.** Label its vertices 0 through 7 in cyclic order. An exterior vertex has a nonempty mask m = Σ 2ⁱ, with i ranging over its cycle neighbors. Testing the graph on these nine vertices leaves only the masks in the following eight rows. For each excluded nonzero mask the certificate gives a four-cycle or an induced eight-vertex path.

| Row | Cycle-neighbor masks |
| --- | --- |
| 1 | 144, 145, 152, 153 |
| 2 | 34, 38, 98, 102, 132, 196 |
| 3 | 72, 76, 200, 204 |
| 4 | 17, 66, 140 |
| 5 | 19, 36, 49, 136 |
| 6 | 33, 35, 68, 70, 100 |
| 7 | 18, 137 |
| 8 | 9, 25, 50, 51 |

Two distinct exterior vertices cannot use the same row. For every pair of masks in a row, including repeats, the certificate supplies a forbidden subgraph for each of the two possible choices of the edge between them. At most eight vertices lie outside, so n ≤ 16. The counting identity on page one gives n ≥ 17 for k ≥ 4.

**A dominating six-cycle.** Label the roots c₀, …, c₅ cyclically, with subscripts modulo six. The vertex cᵢ₊₃ must have some vertex wᵢ at distance at least four. Every cycle root other than cᵢ is within two steps of cᵢ₊₃. Domination therefore makes cᵢ the only cycle neighbor of wᵢ. The six witnesses are distinct.

If an exterior neighbor x of wᵢ attaches to cⱼ, then cⱼ is at cyclic distance at least two from cᵢ₊₃, or the distance to wᵢ would be at most three. Thus j equals i or i ± 1. The latter two cases create the four-cycle wᵢ, x, cⱼ, cᵢ. Every such x therefore has the singleton mask {i}. In particular the six witnesses are mutually nonadjacent.

An exterior vertex can have at most two roots, since no two roots at cyclic distance two can share an additional neighbor. Two opposite roots are impossible: either of them would be within two steps of the entire cycle, and hence within three of the whole graph. Each mask is therefore a singleton or an adjacent pair.

Consider an edge xy outside the cycle. Keep x, y, the cycle and every wⱼ whose singleton mask equals neither mask of x and y. All retained witnesses are adjacent only to their own root in this induced configuration, by the preceding distance argument. For each ordered pair of the twelve possible masks, except equal singletons, the certificate exhibits a four-cycle or an induced eight-vertex path. Consequently every exterior edge joins two singletons with the same root. For an illustration, if x and y have roots 0 and 2, the eight vertices w₃, c₃, c₂, y, x, c₀, c₅, w₅ form an induced path.

Start with the six-cycle, whose L is 12. Each singleton contributes two before edges within its fiber are added. Each adjacent-pair vertex contributes four from its edges minus three from its root triangle. Every edge within a fiber creates a triangle with its root and changes L by at most 2 − 3. Thus L ≤ 2n, contrary to k ≥ 4. This finishes the proof for k = 4.

---

## A proof for graphs without cycles of lengths four through seven

Let G have none of these four cycle lengths. It may have triangles. The cases k ≤ 1 follow from a diametral path, so take k ≥ 2. Write h = ⌊k/2⌋. Repeatedly remove a vertex with λ ≤ h, measuring λ in the remaining induced graph. Each deletion costs at most 2h in L, by the deletion identity on page two. If all vertices were removed, the final isolated vertex would cost zero, giving total cost strictly below 2hn ≤ kn ≤ L(G). Therefore a nonempty induced subgraph H remains with λ ≥ h + 1 everywhere.

Choose a longest induced path in H, index its vertices from one endpoint u starting at zero, and let m = λ(u) − 1 ≥ h. The components of the neighborhood of u are edges or singletons. Omit the component containing the next path vertex. Choose one representative from each of the other m components. Every representative lies outside the path. Each must be adjacent to another path vertex, since otherwise it would extend the path at u. It cannot meet the path vertex at index one, which belongs to the omitted component.

Choose one such attachment index i for each representative. It is at least two. The representative, the endpoint and the initial path segment close a cycle of length i + 2, so i ≥ 6. For two representatives attached at indices i ≤ j, their two edges to u, their two attachment edges and the intervening path segment make a simple cycle of length j − i + 4. This also works when i = j. The forbidden lengths imply j − i ≥ 4. Chords do not affect either deduction.

The last attachment is at least 6 + 4(m − 1), hence the path has at least 4m + 3 vertices. This is at least 2k + 1. If r ≤ k, it is sufficient for #133, and if r ≥ k + 1 the classical radius bound applies. The same reasoning with no cycles of lengths 4 through g − 1 gives p ≥ (g − 4)(m − 1) + g − 1 for g ≥ 5, equivalently p ≥ (g − 4)m + 3.

## What remains
A counterexample must have k ≥ 5, r ≤ k, no four-cycle, and a cycle of length five, six or seven. The seven-vertex-path lemma rules out (k, r) = (5, 2). In every remaining case, n ≥ 28. To see this, k ≥ 6 requires n ≥ 37. If k = 5, radius one is impossible and the lemma covers radius two. For r ≥ 3 the counting identity gives n ≥ 27. At n = 27 equality forces ℓ = 5, no triangles and zero degree variance. A 5-regular graph on 27 vertices would have odd total degree. This proves #133 through 27 vertices without enumerating all those graphs.

The first outstanding case is k = 5, r = 3. A hypothetical counterexample there has no induced eight-vertex path. The eight-cycle certificate also rules out a dominating induced eight-cycle in this case. Camby and Schaudt therefore force a connected dominating subgraph with no induced six-vertex path. Its surrounding vertices are a concrete remaining obstacle.

---

## Verification and sources

**Lean verification.** CycleCases.lean checks 531 explicit forbidden subgraphs for the dominating eight-cycle and the six-cycle with distance witnesses. Each case checks distinct vertices, valid indices and the edges of a four-cycle or every edge and nonedge of an eight-vertex induced path. Its 36 batches cover the prescribed mask families. The six-cycle check uses isolated placeholders when a distance witness is omitted. Such vertices cannot appear in either obstruction.

Endpoint.lean proves the two cycle-length implications for arbitrary indexed path segments, the spacing bound, and the final radius arithmetic. Both Lean files compile with Lean 4.24.0 and its standard library. The reductions from an arbitrary graph, the cited structure theorems and the global counting arguments are given on paper. The package does not contain an end-to-end Lean formalization of the partial theorem or of Conjecture 133.

**Separate computational experiment.** The supplied Python program found and checked a path of the required length in each of 25,184 labeled graph instances. These comprise all 20,876 deletions of at most three vertices from the Hoffman–Singleton graph, 3,828 deletions of up to two vertices with a tail of length two, four or six, and 480 projective incidence or polarity examples and perturbations. Of these, 24,999 had k ≥ 4 and r ≤ k. Different labelings can give isomorphic graphs. This search checks examples; the proofs above establish the universal statements.

## Sources
[1] Ermelinda DeLaViña, Written on the Wall II, Conjecture 133, announced July 12, 2005. Formal Conjectures supplies the precise floor and the two cases.
https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf
https://firsching.ch/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture133/

[2] P. Erdős, M. Saks and V. T. Sós, Maximum induced trees in graphs, J. Combinatorial Theory, Series B 41 (1986), 61–79. Theorem 2.2.
https://www.renyi.hu/~p_erdos/1986-08.pdf

[3] P. van ’t Hof and D. Paulusma, A new characterization of P₆-free graphs, Discrete Applied Mathematics 158 (2010), 731–740.
https://pimvanthof.github.io/p6free.pdf

[4] R. Chen, D. Wu and B. Xu, Structure and coloring of some (P₇, C₄)-free graphs, Theorem 1.3. Published as Structure of some (P₇, C₄)-free graphs with application to colorings.
https://arxiv.org/abs/2302.11115

[5] E. Camby and O. Schaudt, A new characterization of Pₖ-free graphs, Theorem 5.
https://arxiv.org/abs/1402.7213

[6] H. Chen, public research trace on Conjecture 133. The reported small-radius cases at k = 3 overlap with page one. The argument here gives its own derivation.
https://aixiv.online/trace/66/view?page=2
