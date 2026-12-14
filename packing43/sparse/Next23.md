# A proposed route from 34 blocks to two small 23-row searches

Jasonodomjr2 with ChatGPT

## Status

This note proposes an upper bound of 33 for $A(43,12,7)$, conditional on two earlier reductions and the reasoning below. It does **not** supply a Lean proof of that bound. The local graph argument, global counts and transfer to the two searches below need independent review and formalization. The accompanying C++17 program checks the finite searches by ordinary computation. Its output has no role in the trusted Lean proofs. Even a fully verified bound of 33 would leave the case of 33 blocks to resolve.

The coding problem is equivalent to packing seven-element blocks on 43 points with pairwise intersections of size at most one. Assume 34 such blocks exist. Two inputs from the preceding work are needed.

1. Every point has degree at most six, and the possible degree profiles, in increasing order of degree $4,5,6$, are $(0,20,23)$ and $(1,18,24)$.
2. A projection from the packing on 24 rows with seven columns of six symbols, pairwise agreement in at most one position and at most 13 unordered pairs with zero agreements is impossible.

The second input is used only to show that each regular point has at most 23 retained rows. The new argument then selects a 23-row projection with **either a class of six or two classes of five in the same column**. This avoids a search over all other multiplicity patterns.

## Basic counts

Let $d_x$ count blocks through $x$. A regular point has degree six. Put $D=0$ in the first degree profile and $D=1$ in the second, where the unique degree-four point is denoted by $e$. Write $\epsilon_i=1$ if block $i$ contains that point, and zero otherwise. Let $r_i$ count regular points on block $i$, and $g_i$ count other blocks disjoint from it.

Summing point degrees on $i$ counts seven occurrences of $i$ and one for each other block meeting it. Thus

$$
  35+r_i-\epsilon_i=40-g_i,\qquad
  \sum_i g_i=1360-\sum_x d_x^2=32-2D.
$$

For regular $x$ let $P_x$ be the six blocks through $x$. Put $q_x=\sum_{i\in P_x}g_i$. Write $N_x$ for the six other points that share no block with $x$. There are 36 points on the six blocks through $x$ after removing $x$, leaving six such points. For any block $i$ outside the pencil, put $j_i=|i\cap N_x|$. Since $i$ meets each pencil block in at most one point,

$$
  j_i=1+\#\{k\in P_x:i\cap k=\varnothing\},\qquad
  \sum_{i\notin P_x}(j_i-1)=q_x .
$$

Retain the rows with $j_i=1$. These have one point from each pencil block after removing $x$, and one from $N_x$. These seven disjoint classes of six points give the columns of the projection. An agreement means the original blocks meet.

There are $28$ blocks outside the pencil. Their number of unordered disjoint pairs is $16-D-q_x$, since the pencil has no internal disjoint pair. If there were $m\ge24$ retained rows, one could trim to 24 by deleting a row incident with a disjoint pair whenever any remain. As $m\ge28-q_x$, at most

$$
  \max(0,16-D-q_x-(m-24))\le12
$$

pairs would remain, contradicting input 2. If using the 33-block formulation of that input, retain the 24 rows and the six pencil blocks, then add any three remaining blocks to reach 33. Therefore $q_x\ge5$ for every regular $x$. Call a regular point *low* if $q_x=5$.

At a low point exactly five outside rows are lost, each with $j_i=2$. The 23 retained rows have at most $11-D$ unordered disjoint pairs. The five lost rows define a simple graph $H$ on $N_x$. Its edges are precisely the pairs of points in $N_x$ sharing a block. Each lost row gives one edge, and no pair occurs twice.

## Why the special column must occur

For a low point $x$, write $R$ for the regular points in $N_x$. Counting appearances in the 28 outside rows gives

$$
  33=\sum_{y\in N_x}d_y=30+|R|-\mathbf{1}_{\{e\in N_x\}},
$$

where the final indicator is zero if $D=0$. Thus $|R|$ is three or four. Each $y\in N_x$ occurs in the special column of the projection exactly $d_y-\deg_H(y)$ times.

The following elementary fact will be useful twice. If two distinct regular points $y,z$ share a block, then $|N_y\cap N_z|\le1$. Indeed, the other five blocks through $z$ each contain a point of $N_y$, and those points are distinct because $z\notin N_y$.

Suppose, for contradiction, that at **every** low $x$, the special column has no class of six and at most one class of five. Every vertex of $R$ must have positive degree in $H$, and at most one has degree one.

* If $yz$ is an edge between regular vertices, then each of the other four vertices is adjacent to $y$ or $z$ in $H$. Otherwise it and $x$ would both belong to $N_y\cap N_z$. There are only five edges, so each of the four is a leaf. Choose a third regular vertex $w$, say adjacent to $y$. Apply the same argument to $yw$. Since $w$ is a leaf, all vertices except $y$ must be adjacent to $y$. This forces at least two regular leaves, a contradiction.
* Therefore each edge meets $R$ in at most one vertex. Four regular vertices would require at least seven incidences. Hence $|R|=3$ and their degrees are $1,2,2$. All five edges have one regular endpoint and one other endpoint. In the graph on regular points where adjacency means **no shared block**, $x$ and these three neighbors form a complete graph of size four.
* At most one nonregular endpoint has degree three in $H$. At least two edges therefore have a nonregular endpoint $v$ of degree at most two. For such an edge $uv$, choose a regular $w\in R$ nonadjacent to $v$ in $H$. Then $w\ne u$, and $w$ is also nonadjacent to $u$ in $H$. The block $i$ containing $uv$ contains two members of each of $N_x,N_w$. It misses a block of each of $P_x,P_w$, and the two pencils are disjoint since $w\in N_x$. Thus $g_i\ge2$.

In short, every low point lies in a regular four-clique of missed pairs and loses at least two distinct blocks with $g_i\ge2$. If $D=1$, every low point shares a block with $e$.

### A global contradiction in each degree profile

Let $z$ count low points, $t=\sum_i g_i(g_i-1)$, and $G=\sum_i\epsilon_i g_i$. The integer $t$ is even. Double-counting gives

$$
  \sum_{x\ {\rm regular}} q_x=\sum_i r_i g_i
       =4(32-2D)+G-t.
$$

**One exceptional point.** For $D=1$ there are 24 regular points. The preceding display gives $z\ge24-G+t$, since every regular point that is not low contributes at least six. But all low points occur on the four lines through $e$, whose total number of regular incidences is $\sum_{i\ni e}(6-g_i)=24-G$. Thus $t=0$, so every $g_i\le1$ and $G\le4$. At least 20 low points exist, contradicting the two costly lost rows required at any low point.

**No exceptional point.** For $D=0$ there are 23 regular points and $G=0$. The total excess of their $q_x$ above five is $13-t$, whence $z\ge10+t$. Count the incidences between low points $x$ and their lost blocks $i$ satisfying $g_i\ge2$. For a fixed $i$, such an $x$ lies on a block disjoint from $i$. Each such block $k$ has $g_k\ge1$, so $r_k=5-g_k\le4$. Thus

$$
  2z\le4\sum_{i:g_i\ge2}g_i\le4t.
$$

Consequently $10\le t\le13$, with $t$ even. For $t=10$, exactly 20 points are low and the remaining three each have $q_x=6$. For $t=12$, exactly 22 points are low and the remaining point has $q_x=6$.

In the graph on regular points joined when they share no block, each vertex has degree $q_x-2$. Indeed $\sum_{y\in N_x} d_y=28+q_x$, also equal to 30 plus its number of regular neighbors. Thus every vertex has degree three or four. There are at most three non-low vertices, so each of them has a low neighbor. The four-cliques centered at low points therefore cover all 23 vertices.

Distinct such cliques are disjoint. Two sharing one or two vertices force a shared vertex to have degree at least five. If they share three vertices, the two outside vertices have at least three common missed points. By the elementary fact above they cannot share a block, so together the vertices form a five-clique. This is impossible because the clique contains a low vertex of degree three. A partition of 23 vertices into four-cliques is impossible.

This proves the proposed reduction to the two special column patterns, subject to the stated inputs and review of this argument.

## The finite searches

Let $M$ be a class of six or five rows in the special column. In each of the other six positions, the entries in $M$ are distinct. Rename the symbols separately in each position so that these rows become constant on the six positions. With six marks the constants are all six symbols, and with five marks they are $1,\dots,5$, leaving zero spare. Call each remaining row with its special coordinate removed a *tail*. All tails agree in at most one position with one another. They cannot repeat any marked symbol. Two tails with the same special symbol must have zero agreements, in which case call them deranged.

### Six marks

All 17 remaining tails are permutations. Among their five possible special symbols one occurs at least four times. Select four such rows as a seed and seek 13 more permutations. The program branches on compatible choices and prunes by greedily coloring their compatibility graph. No completion can use two vertices of one color.

### Two classes of five

Let $D'$ be the five tails of the second class and $T$ the other 13 tails. Only zero can repeat. Each tail has at least one zero. Since the tails of $D'$ are pairwise deranged they have at most six zeros in total. Thus at least four of the five are permutations. Write $a(w)$ for its number of zeros minus one. This is exactly the number of rows of $M$ it misses, as there are $5-a(w)$ distinct nonzero symbols. The unordered disjoint pairs involving a marked or seed row total

$$
 c=\sum_{v\in D'} a(v) +
 \sum_{w\in T}\left(a(w)+\#\{v\in D':v,w\text{ deranged}\}\right).
$$

The program sorts candidates by this additive charge and prunes whenever the cheapest remaining choices would make $c>11$.

### Symmetry and final bound

To normalize four permutation tails, select one as $r$. For a symbol permutation $f$, send the entry $w(i)$ to $f(w(i))$ in position $f(r(i))$. This sends $r$ to the identity while preserving all agreement counts. In the two-fives case $f$ fixes zero. The code enumerates four-row seeds containing the identity, discarding only images of earlier seeds. It appends every permitted deranged fifth tail when needed, then uses the same transformations to remove duplicate seeds.

For the six-mark case take $T$ to be all 17 permutations, including its seed, and $c=0$. In either search form the derangement graph on $T$. For $w\in T$, let $V_w$ be its neighbors and let $\omega(V_w)$ be the maximum clique size in the subgraph they induce. The other rows with $w$'s special symbol form a clique in $V_w$. Thus the directed disjoint-pair count is at least

$$
  2c+\sum_{w\in T} (|V_w|-\omega(V_w)).
$$

The C++ program computes the maximum clique size by including or excluding the least remaining vertex. A bound above 22 at each terminal set contradicts the projected limit of eleven unordered pairs.

## Reproduction and remaining work

Compile and run `next23.cpp` with a C++17 compiler.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic next23.cpp -o next23
./next23
```

The run here took approximately three seconds after compilation.

| Branch | Seed representatives | Completed sets tested | Minimum directed lower bound |
|---|---:|---:|---:|
| Six marks, four chosen permutations | 56 | 3,304 | 28 |
| Two classes of five | 793 | 676 | 24 |

These counts are for the specific search orders and reductions in the program. Neither count is a count of isomorphism classes of complete arrays. The program throws an exception for any terminal bound at most 22.

A Lean implementation can reuse the 24-row permutation relabelings, bit masks and coloring verifier. The price of a terminal set can be bounded with the existing matching and triple tests instead of computing the full clique number, provided each individual leaf checks successfully. The graph argument selecting the 23-row projection still needs its own Lean proof.

Early certificate generation for two fives yielded about 141,000 branching decisions. The comparable 24-row search used about 12 CPU minutes for kernel verification. A provisional estimate for this 23-row branch is 12–20 CPU minutes. A separate six-mark certificate generator produced about 22,000 coloring leaves and 718,000 candidate visits, suggesting a further 25–40 CPU minutes. These planning estimates still need an end-to-end timing run. They exclude formalizing the missing analytic steps and independently replaying the completed proof.

