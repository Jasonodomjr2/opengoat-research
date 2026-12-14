# Why every regular point yields at most 22 rows

**Jasonodomjr2 with ChatGPT · Computer-assisted proof draft**

Consider 33 seven-element subsets of a 43-element set. Two distinct blocks may share at most one point. Write

- $d_y$ for point degree and $f_y=6-d_y$ for deficit,
- $D=\sum_y f_y(f_y-1)/2$,
- $G$ for the graph joining disjoint blocks,
- $U$ for the graph joining points that never occur together in a block.

Counting incidences gives $\sum f_y=27$. Counting intersecting pairs at their unique common point gives

$$
 |E(G)|=\binom{33}{2}-\sum_y\binom{d_y}{2}=18-D.
$$

Point degrees are at most seven, since each incident block uses six new companions. A point of degree seven contributes one to D. Its seven companion groups yield 26 rows with at most 17 disjoint pairs. Repeatedly delete a vertex of maximum degree three times. The remaining edge totals are at most 15, 13, 11 successively, since any graph of maximum degree one has at most half as many edges as vertices. This contradicts the [23-row lemma](../lemma/Unified.md). All deficits are now nonnegative.

Call a point of degree six regular. Its six blocks are its pencil. For each block B let $F_B=\sum_{y\in B} f_y$. Its degree in G is $g_B=32-\sum_{y\in B}(d_y-1)=F_B-3$.

For a regular x put $h_x=\sum_{y\in U(x)} f_y$, where U(x) is its set of six missed points. Each of the 27 blocks off the pencil misses exactly $j_B=|B\cap U(x)|-1$ pencil blocks. Therefore

$$
 \sum j_B=9-h_x,\quad \delta_x=\sum\max(0,j_B-1),\quad
 N_x=\#\{B:j_B=0\}=18+h_x+\delta_x.
$$

The retained blocks are rows of length seven on six symbols, one point from each of the six pencil groups and one from U(x). Two rows agree in at most one column. Joining pairs agreeing nowhere gives the leave graph. It has $e\le18-D-(9-h_x)=9+h_x-D\le N_x-9-D$ edges.

## Input from the extension search

The finite input here is the absence of a 33-block extension of any such 21-row array with e ≤ 12 having either a class of size six or a class of size five for which at least eleven other rows meet every member. A class fixes a column and symbol. The latter eleven rows are precisely permutation tails after the five-row normalization. The extension calculation tries every choice of U(x) column.

For any $N\ge21$ retained rows with $e\le N-9-D$, a six-row class is consequently impossible. So is a five-row class incident to at most $N-16$ leave edges. Keep the class and delete $N-21$ outside rows, first deleting outside endpoints of incident edges while any remain. Next delete outside endpoints of arbitrary leave edges, then arbitrary outside rows. Since the class is independent in the leave, this leaves at most twelve edges and at most five touching the class. At least eleven of the other sixteen rows meet all five. The original blocks give a forbidden extension.

## A small arithmetic calculation

Suppose $N_x\ge23$. Delete endpoints of leave edges whenever possible until 23 rows remain. If the edge count ever drops to zero we already contradict the 23-row lemma. Thus $12\le e\le14-D$ and the five-row classes all have at least eight leave incidences. The following calculation also applies to the separate 24-row classification.

For n rows let $s_C$ be the size of class C, $w_C=4-s_C$, $d_i'$ the leave degree of row i, $L=2e$, $V=\sum_i (d_i')^2$, and $t_C=\sum_{i\in C}d_i'$. Count all 42 classes, including empty ones. Then

$$
 \sum_C w_C^2=n^2-50n+672-L,\qquad
 \sum_{C\ni i} w_C=22-n+d_i'.
$$

In fact $\sum s_C=7n$ and $\sum s_C^2=n^2+6n-L$. The seven classes of row i have total size $n+6-d_i'$. Expanding the squares and counting each agreeing pair exactly once gives

$$
 \sum_C t_C^2=6V+L^2-2\sum_{ij\text{ in leave}}d_i'd_j'
 \le4V+L^2+L,
$$

using $d_i'd_j'\ge d_i'+d_j'-1$ on edges. Thus

$$
 \sum_C(t_C-2w_C)^2\le L^2+(4(n-22)-3)L+4(n^2-50n+672).
$$

In each column the six class totals sum to L. Start each five-row class at eight, each remaining class at zero. Empty classes must stay zero. Repeatedly increase a nonempty class having least shifted value, until the total reaches L. This minimizes the sum of squares over these integer relaxations, since each increase costs twice the current shifted value plus one. Reject a column whose initial sum already exceeds L.

[profiles.py](profiles.py) tries every multiset of seven sorted column shapes with maximum entry five, computing L from the shape and comparing this minimum to the bound. Of 31,824 profiles for n = 23, just nine pass with e ≤ 14. They have e equal to 13 or 14 and k, the number of five-row classes, equal to four or five. In particular D ≤ 1. Run with Python 3.10 or later and compare with [profiles.txt](profiles.txt).

## The nine remaining profiles are impossible in a packing

A five-row class C in a column containing b five-row classes meets at most $k-b-2$ other five-row classes. Indeed in each other column it uses five distinct symbols, omitting one. Each row of C has leave degree equal to the sum of w over the other six columns. The contribution to $t_C$ from one other column is one minus the omitted w, since its six w values sum to one. This is at most one unless a five is omitted, when it is two. Reaching eight requires at least two omitted fives.

Let $m_i$ count the five-row classes containing row i, and $u_i$ indicate whether one of them belongs to the U(x) column. Each pair of classes in different columns meets at most once. Thus

$$
 \sum_i\binom{m_i}{2}\le k(k-3)/2,\qquad
 \sum_{m_i\ge2}u_i(m_i-1)\le2,
$$

where the second bound uses $b(k-b-2)\le2$ for the U(x) column. A five outside that column corresponds to a regular point because that point also lies on a pencil block. Since D ≤ 1, there is at most one point with deficit two and all others have deficit at most one. Let $z_i$ indicate the presence of that exceptional point on row i. We have $\sum z_i\le4D$ and

$$
 d_i'\le g_{B_i}=F_{B_i}-3\le 4-m_i+u_i+z_i.
$$

For $m_i\ge2$ this implies

$$
 (m_i-1)(d_i'-1)\le\binom{m_i}{2}+u_i(m_i-1)+z_i.
$$

For $m_i=2$ substitute directly. For $m_i\ge3$ use $3-m_i\le0$ and $z_i\le1$. A row in no five has $d_i'\ge1$ by the row identity. Summing the identity $m_i d_i'=d_i'+m_i-1+(m_i-1)(d_i'-1)$ and using $\sum m_i=5k$ gives

$$
 8k\le\sum_i m_i d_i'
 \le 2e+5k-23+k(k-3)/2+2+4D.
$$

Substitute $2e\le28-2D$ to obtain $3k\le7+k(k-3)/2+2D$. For k = 4 this says 12 ≤ 11 at best. For k = 5 it says 15 ≤ 14 at best. This contradiction proves **N ≤ 22 and h + δ ≤ 4 for every regular point**.
