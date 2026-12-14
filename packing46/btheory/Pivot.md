# A pivot exists without assuming either leave is connected

**Claim.** In any hypothetical family of 46 seven-point lines on 46 points with no repeated pair, some point $p$ has three missed points whose pairs all occur. They may lie on a single line or on three distinct lines.

Each point lies on seven lines by the bound $6r\le45$ and averaging. Thus the point leave $A$ joining pairs that never occur is cubic. Each line meets 42 others, so the line leave $B$ joining disjoint lines is cubic as well. Write $N$ for the point-by-line incidence matrix. Counting intersections gives

$$
 NN^T=6I+J-A,\qquad N^TN=6I+J-B,\qquad AN=NB.
$$

The last identity follows by associativity and the constant row and column sums. The matrix $6I-A$ is positive definite since $A$ is cubic. Thus $N$ is invertible and the leaves are similar. They have the same number $T$ of triangles, one-sixth the trace of the cube. Adding $J$ to $6I-A$ replaces the eigenvalue 3 on the constants by 49, so

$$
 \det(6I-A)/3 = (\det N/7)^2. \tag{1}
$$

## Reducing to four disjoint lines

We use the [general cut inequality](https://github.com/Jasonodomjr2/opengoat-research/tree/11ec224408d9f149726f70bc93be0989c5f83dd3/configuration-cuts), specifically that every positive cut in either cubic leave has size at least three. Two overlapping triangles in a cubic graph share an edge. Their four vertices would have at most two outgoing edges, so they form an isolated $K_4$.

Suppose every point lies in a triangle of $A$. Outside the isolated $K_4$ components the triangles are disjoint and partition the remaining points. Each vertex of a triangle has one external edge, giving a perfect matching. Contract the triangles to vertices. The graph is cubic and has no loops. Parallel edges between two vertices would put at most two edges across the cut around their two triangles. The cut must then be zero. So the only nonsimple component possible after contraction is a pair of vertices with three parallel edges, denoted by $D_2$. Before contraction this component is a six-point triangular prism. All other non-$K_4$ components have order divisible by six and at least twelve, since their contractions are simple cubic graphs.

Let $k$ and $k'$ count the $K_4$ components of the point and line leaves, respectively. Every $K_4$ contains four triangles, and all other triangles are disjoint. The number of vertices outside triangles in the point leave is $46-3T+8k=0$. In the line leave it is $46-3T+8k'\ge0$. Thus $k'\ge k$, and the first equation gives $k\equiv1\pmod3$, so $k\ge1$.

Each line $K_4$ gives four pairwise disjoint lines. Their union $U$ of 28 points is closed under adjacency in $A$. Indeed the six other lines through a point of one selected line must all meet each of the other three selected lines, since each selected line is already disjoint from three lines. They meet each one at six different points. This gives exactly one missed point on each of the other three lines. Hence the four lines form four groups with a perfect matching of leave edges between each pair of groups. Each component inside $U$ has the same number of points in all four groups by those matchings. In particular, a six-point prism must lie outside $U$.

If $k'\ge2$, take two such unions. They intersect in 16 points since each of the four lines of one family meets all four lines of the other, giving 16 distinct intersections. Exactly six points lie outside both. These six form a union of components, necessarily a prism. No such union $U$ can contain this prism. Within the remaining 40 points, the complements of all the unions $U$ are pairwise disjoint sets of 12, since any two unions together cover exactly 40. This gives $k'\le3$, which also holds if $k'=1$. It follows that **$k=1$**.

## Two small graphs

Choose any line $K_4$ and its union $U$. The unique point $K_4$ lies inside $U$ because 28 is not divisible by six. Thus $U$ has the $K_4$ and eight triangles. Its complement has six triangles. Denote the two graphs obtained by contracting the eight and six triangles separately by $H_8,H_6$, using the same letters for adjacency matrices with multiplicities.

* Each of the four groups in $U$ contains one point of its $K_4$ and six other points. Each triangle uses three different groups, so each group is missing from exactly two triangles. For a triangle missing group $i$, its vertex in group $j$ has its external edge going to group $i$, where the triangle at the other end must miss $j$. Thus $H_8$ is a two-fold cover of $K_4$, with groups given by the missing group of each triangle and a perfect matching between any two groups. The cover may be disconnected.
* A connected simple cubic graph on six vertices is $K_{3,3}$ or the triangular prism, since its complement is a six-cycle or two disjoint triangles. The other possibilities for $H_6$ are $D_2$ together with $K_4$, or three copies of $D_2$.

## The square obstruction

On the $3t$ points from $H_t$ let $R$ be the adjacency matrix of the external matching and $C$ the disjoint-triangle membership matrix of size $3t$ by $t$. On these points $6I-A=7I-R-CC^T$. We have $R^2=I$, $C^TC=3I$, $C^TRC=H_t$. The determinant lemma gives

$$
\det(7I-R-CC^T)
=48^{3t/2}\det\left(I-C^T\frac{7I+R}{48}C\right)
=48^{t/2}\det(27I-H_t).
$$

Write $d(M)=\det(27I-M)$. On the isolated point $K_4$, the determinant of $6I-A$ is $3\cdot7^3$. Thus (1) gives

$$
 (\det N)^2=49\cdot7^3\,48^7\, d(H_8)\,d(H_6).
$$

In the two-fold cover $H_8$, order the two vertices within each group. On vectors constant within groups, adjacency acts as the ordinary adjacency of $K_4$. On vectors opposite within groups, it acts as a signed adjacency matrix $S$ with $+1$ for an order-preserving matching and $-1$ for an order-reversing matching. Thus $d(H_8)=24\cdot28^3\,d(S)$. So $(\det N)^2 = 49\cdot7^3\cdot48^7\cdot24\cdot28^3\cdot d(S)\cdot d(H_6)$.

| Graph $H_6$ | $d(H_6)$ | Residue of $d(H_6)$ modulo 17 |
|---|---:|---:|
| $K_{3,3}$ | $24\cdot30\cdot27^4$ | 7 |
| Triangular prism | $24\cdot26\cdot27^2\cdot29^2$ | 12 |
| $D_2$ and $K_4$ | $24\cdot30\cdot24\cdot28^3$ | 6 |
| Three $D_2$ | $(24\cdot30)^3$ | 12 |

These determinants follow from the spectra. The nonzero eigenvalues of $K_{3,3}$ are $3,-3$. The prism has eigenvalues $3,1,0,0,-2,-2$ from the three-cycle and the two-vertex edge by adding their eigenvalues. The eigenvalues of $D_2$ are $3,-3$.

Switching the labels within a group changes the signs incident to its vertex in $S$ and preserves the sign product on each triangle. Those products determine the signing up to switching, because we can make all three edges at one vertex positive. The number of negative triangle products is even as each edge occurs twice. Up to permuting vertices there are just three patterns, represented by all positive edges, all negative edges or one negative edge.

| Signed $K_4$ | $d(S)$ | Residue of $d(S)$ modulo 17 |
|---|---:|---:|
| All positive | $24\cdot28^3$ | 1 |
| All negative | $30\cdot26^3$ | 8 |
| One negative | $(27^2-5)(27^2-1)$ | 4 |

In the last row the two endpoint pairs, the negative edge and its opposite edge, have difference vectors of eigenvalues $1,-1$. On vectors constant on each pair the matrix has rows $(-1,2),(2,1)$, giving eigenvalues $\pm\sqrt5$.

Modulo 17 the constant factor $49\cdot7^3\cdot48^7\cdot24\cdot28^3$ is 15. The only possible residues of $(\det N)^2$ from the two tables are therefore 3, 5, 6, 7, 10 and 12. The squares modulo 17 are 0, 1, 2, 4, 8, 9, 13, 15 and 16. This contradicts (1). Hence some point $p$ is in no triangle of the point leave. Its three missed points are pairwise collinear. If any two of their three pair lines coincide, all three lines coincide by uniqueness. This gives exactly the desired alternatives. The same argument applies on the dual side.

The proof needs no catalog of graphs. The optional check in `pivot.py` uses integer arithmetic on the small matrices and the expanded point leaves to check all determinant calculations directly.

The Lean file `PivotArithmetic.lean` computes the signed determinant by direct expansion for every choice of the six signs. Given the four possible spectral expressions for $d(H_6)$, the theorem `all_signs_impossible` excludes every integer square (take the absolute value of the determinant) using reduction modulo 17. The geometry and the determinant factorization above are ordinary mathematical arguments. Run `sh check.sh` here with Python 3 and Lean 4.36.0 to reproduce both checks.
