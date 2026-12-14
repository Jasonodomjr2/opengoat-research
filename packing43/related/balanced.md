# A square obstruction for balanced packing arrays

Working note for Jasonodomjr2. This argument needs no classification, exhaustive search, or external theorem. Priority has not been established.

## Statement

Let \(q\geq3\). Suppose there are \(q(q-1)\) rows in \(q+1\) columns with \(q\) symbols such that every symbol occurs \(q-1\) times in each column, and distinct rows agree in at most one column. Then

- if \(q\equiv1,2\pmod4\), the integer \(q-1\) is a square,
- if \(q\equiv0,3\pmod4\), the integer \(q+1\) is a square.

In particular, seven partitions of 30 objects into six groups of size five cannot have all cross-partition intersections of size at most one. Equivalently, this excludes a resolvable group divisible design of block size five and type \(2^{15}\). It also excludes precisely the following case of a linear packing of 37 seven-sets on 43 points. If just one point has degree seven, then every other point has degree six by the incidence count. The seven blocks through that point give seven columns. Each of the 30 other blocks meets all seven in one point each, because the seven punctured blocks partition the 42 remaining points. These intersection points supply the symbols and satisfy all hypotheses.

The bound on **unrestricted** seven-column hexary packing arrays is much stronger. A. Sadhu, [*Optimal Hexary Packing Arrays*, Theorem 1.1](https://arxiv.org/abs/2608.01606), reports at most 24 rows by computer search. The contribution pursued here is a standalone structural argument across orders.

## 1. A forced graph

A cell means a column together with a symbol, identified with the set of rows using that symbol in that column. Each row agrees with precisely \((q+1)(q-2)=q(q-1)-2\) other rows. There is a unique other row with which it has no agreement. Pair the rows accordingly, and let \(M\) be this matching's permutation matrix.

Write \(B\) for the incidence matrix with rows as above, and the \(q(q+1)\) cells as columns. Let \(K\) have entry one precisely for cells of the same column, including its diagonal. Join two cells from distinct columns if disjoint, and write \(P\) for this simple graph's adjacency matrix. A cell meets \(q-1\) different cells in every other column, leaving exactly one neighbor there. Thus the graph is \(q\)-regular, with perfect matchings between column classes.

With \(J\) an all-ones matrix of the appropriate size,

\[
BB^T=qI+J-M,\qquad B^TB=(q-1)I+J-K-P.
\]

Expanding \(BB^TB\) two ways gives \(BP=J-B+MB\). Indeed \(BK=J\), \(BJ=(q+1)J\) and \(JB=(q-1)J\). Since \(KP=J-K\), this implies

\[
Q:=B^TMB=B^T(BP-J+B)=(q-1)I+J+(q-2)P-P^2.
\]

As \(Q\ge0\) entrywise, any distinct nonadjacent vertices have at most one common neighbor. So each open neighborhood is a disjoint union of cliques. An induced path with two edges there would give two common neighbors for its endpoints.

No clique has size \(q+1\), since its cells would require \((q+1)(q-1)>q(q-1)\) distinct rows. A neighborhood therefore has at most \(\binom{q-1}{2}\) edges, with equality precisely for a clique on \(q-1\) vertices and one isolated vertex. This follows by moving vertices from smaller to larger parts until the largest reaches \(q-1\).

To see that every neighborhood attains equality, first observe

\[
\operatorname{tr}(PQ)=\sum_{r,c}(BP)_{rc}(MB)_{rc}
=2q(q-1)(q+1).
\]

Each entry of \(BP\) on the support of \(MB\) equals two since paired rows have disjoint supports. In the formula for \(Q\), use \(\operatorname{tr}(P)=0\) and \(\operatorname{tr}(PJ)=\operatorname{tr}(P^2)=q^2(q+1)\). We get

\[
\operatorname{tr}(P^3)=q(q+1)(q-1)(q-2).
\]

Each diagonal entry of \(P^3\) is twice the number of edges of the corresponding neighborhood. The sum reaches the upper limit, as required.

## 2. From cells to cycle covers

Every vertex belongs to a unique clique of size \(q\) and has one further neighbor outside that clique. The cliques partition the graph into \(q+1\) parts. Each clique misses exactly one column class. Each column has \(q\) cells in different cliques, so misses just one clique. Label a clique by its missing column. Denote by \((i,j)\) the cell from column \(i\) in clique \(j\), for \(i\ne j\).

The outside neighbor of \((i,j)\) is \((j,i)\). Indeed the outside neighbor must lie in column \(j\), the one column missing from its clique, and conversely it belongs to the clique missing column \(i\). This edge lies in no triangle, so \(Q_{(i,j),(j,i)}=q-1\). Hence all \(q-1\) rows through \((i,j)\) are paired with rows through \((j,i)\).

A row selects one cell per column and at most one per clique. Regard selected cells as arcs \(i\to j\). They form a permutation of \(q+1\) labels with no fixed points and no 2-cycles, since an outside edge cannot lie in a row. Its paired row gives exactly the reverse arcs.

The \(d=q(q-1)/2\) pairs are therefore spanning 2-factors of the complete graph on \(q+1\) labels, each supplied with a choice of orientation on its cycles, taken up to simultaneous reversal. Choose one row per pair. Two chosen rows agree once, and the first agrees once with the reverse of the second. Thus the two 2-factors share exactly two edges, one oriented alike, the other oppositely. Conversely, any \(d\) such oriented 2-factors give the required array by taking each orientation and its reverse. For balance, if \(n_e\) counts occurrences of edge \(e\), then \(\sum_e n_e=d(q+1)\) and \(\sum_e\binom{n_e}{2}=2\binom{d}{2}\). These imply \(\sum_e(n_e-(q-1))^2=0\).

## 3. Two integer determinants

Put \(h=\binom{q+1}{2}=d+q\). Let \(R\) be the \(d\times h\) binary incidence matrix of the 2-factors against the edges. Then \(RR^T=(q-1)I_d+2J_d\). If \(s_i\) is the incidence vector of all edges at vertex \(i\), append to \(R\) the \(q\) rows \(s_i-s_0\) for \(i=1,\ldots,q\). These differences are orthogonal to the factor rows since every vertex has degree two. Their Gram matrix is \((q-1)(I_q+J_q)\). For the resulting square integer matrix \(U\),

\[
\det(U)^2=(q-1)^{d-1}(q-1+2d)(q-1)^q(q+1)
=(q-1)^h(q+1)^2.
\]

Thus for odd \(h\) the integer \(q-1\) is a square. At \(q=6\) the right hand side is \(5^{21}7^2\), an immediate contradiction.

For the other parity, fix reference directions on all edges. In each chosen oriented factor replace occurrences by \(+1\) or \(-1\) according to direction. These signed rows have Gram matrix \((q+1)I_d\), since two shared edges cancel in the dot product. Append the signed vertex-edge incidence rows for vertices \(1,\ldots,q\), using the same reference directions. Each cycle has zero net flow at each vertex, so the two sets of rows are orthogonal. The appended rows have Gram matrix \((q+1)I_q-J_q\). For this square integer matrix \(V\),

\[
\det(V)^2=(q+1)^d(q+1)^{q-1}=(q+1)^{h-1}.
\]

For even \(h\) this forces \(q+1\) to be a square. The two parity cases give the stated congruences.

## 4. Relation to prior work

The permutation families of §2 are the *sharply deranged families* studied by S. Adriaensen, J. Bamberg and J. Williford, [*On configurations that are nearly generalised polygons*, arXiv:2611.17855](https://arxiv.org/abs/2611.17855), pp. 8–10. Their paper relates these families to regular antipodal planes, proves the square obstructions and stronger conditions for those planes (pp. 4–5), and reports nonexistence for orders 4 through 14. Consequently the same exclusions apply to the balanced arrays here. The reduction from the balanced array to the permutation family in §§1–2 is the step worth comparing with further literature. No priority claim is made.

Here is the connection to their matrices explicitly. Add one extra coordinate to the factor rows, all zero. Append all \(q+1\) unsigned vertex stars with entry one in the extra coordinate. Any two rows now intersect in two positions, including two stars since they share an edge and the extra coordinate. This is the incidence matrix of a biplane. Instead use the signed factor rows and signed vertex stars with entry one in the extra coordinate. The appended rows now have pairwise dot product zero since two stars have opposite signs on their common edge. The result is a balanced weighing matrix of order \(h+1\), weight \(q+1\), with the preceding biplane as support.
