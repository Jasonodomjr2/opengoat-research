# Case A on 46 points

## Hypothesis and first counts

Consider 46 distinct seven-point lines on 46 points with no pair of points repeated. Each point is on at most seven lines, since each such line needs six different partners. The average is seven, so every point has degree seven and misses exactly three other points. Each line meets exactly 42 other lines, six at each point, and is disjoint from exactly three.

**Case A** assumes some point $p$ has its three missed points $T$ on one line $L$. Call them tags. The seven lines through $p$, with $p$ removed, partition the other 42 points outside $T$ into seven groups of six. No line away from $p$ uses two points of a group. The four further points on $L$, called heavy points $h_0,\dots,h_3$, therefore belong to four different groups $H_0,\dots,H_3$. Write $X_i=H_i\setminus\{h_i\}$ for the five low points in each. The other three groups are $V_0,V_1,V_2$.

The three lines through $p$ corresponding to the $V$ groups exhaust the lines disjoint from $L$. Thus every other line away from $p$ and different from $L$ meets $L$ exactly once. There are six further lines through each tag, giving 18 **tagged lines**, and five further lines through each heavy point, giving 20 **plain rows**. Write $R_i$ for the five rows through $h_i$. This accounts for all $7+1+18+20=46$ lines.

## The central array

A plain row meets all seven groups. Each row of $R_i$ uses $h_i$, one low point from each $X_j$ for $j\ne i$, and one point from each $V$ group. Two rows in $R_i$ already meet at $h_i$. Thus the five choices in each $X_j$ for $j\ne i$ are all different. The 20 by 20 incidence array between rows and low points consists of zero diagonal blocks and twelve off-diagonal permutation matrices of order five. Rows in different groups can share at most one low point.

Conversely, this last test is sufficient for compatibility of the partial rows with one another, with $L$ and with the lines through $p$, before adding the $V$ points. Relabeling the rows or low points within their groups, or simultaneously relabeling the four indices, preserves every completion. Using these relabelings requires no symmetry of the full configuration.

## The three remaining columns

Each low point occurs in three plain rows, one in each of the three other row groups. It occurs on its line through $p$, so it needs three tagged lines, one through each tag.

For a point $v$ of a $V$ group let $S(v)$ be its set of plain rows. It lies on at most one row in each $R_i$ and at most one line through each tag. Besides its line through $p$ it needs six lines. Thus $3\le |S(v)|\le4$. Each $V$ group partitions the 20 rows into six classes of sizes $4,4,3,3,3,3$. Each row group uses five distinct points in that column, so the four triples miss different row groups.

Call a pair of rows available if they come from different groups and share no low point. Within each class all pairs must be available. No row pair may occur together in classes from two different columns. These conditions suffice to complete all 20 plain rows without a repeated pair. For each pair of row groups, 25 row pairs start out possible, ten are taken by the two shared low columns, and each of the three $V$ columns uses four more. Exactly three row pairs between the groups remain disjoint.

## A final necessary test

Each tagged line uses its tag and six points from six distinct groups, all chosen from the low points and $V$ points. For each such point $x$ let $S(x)$ be the plain rows containing it. The six sets $S(x)$ on a tagged line must be pairwise disjoint, since a plain row cannot meet that line twice.

For any fixed tag, its six lines use each low point exactly once. Therefore each $H_i$ is omitted from exactly one of those lines. The other two lines omit a $V$ group. Over all tags, twelve lines must use three low points and all three $V$ groups, and six lines must use four low points and two $V$ groups. Every low point needs three distinct compatible six-point sets. Every $V$ point needs $6-|S(v)|$ of them. Reusing the same set even at different tags would repeat a point pair.

A failure of any of these necessary conditions excludes the candidate. A candidate passing them would still need a simultaneous choice of all 18 lines satisfying all incidences and pair constraints. None of these reductions needs a hypothesis on connectedness, triangles, automorphisms or the general cut inequality.
