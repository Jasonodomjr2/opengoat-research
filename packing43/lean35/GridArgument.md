# Two pencils with four common misses

Jasonodomjr2 with ChatGPT

This note derives the finite grid problem in `Packing43.Mixed.GridSeed` from a hypothetical packing of 33 blocks of size 7 on 43 points with pairwise intersections of size at most one. The reduction uses the degree cap of 6. Its endpoint is a finite rejection problem. Verifying that rejection is a separate step.

## The geometry

Write $d_z$ for the number of blocks through $z$ and $f_z=6-d_z$. A point is regular if $d_z=6$. Write $N_z$ for the points that never occur with $z$. The six blocks through a regular point $x$ form its pencil, cover 36 other points, and leave $|N_x|=6$. Every block outside that pencil meets $N_x$, since otherwise its seven points would meet six pencil blocks at most once each.

Suppose regular points $x,y$ miss one another and $P=N_x\cap N_y$ has size four. Then

$$
N_x=P\cup\{y,u\},\qquad N_y=P\cup\{x,v\}.
$$

The 12 pencil blocks are distinct. The 21 remaining blocks will be called exterior rows. Off $P\cup\{x,y\}$ there are 37 points, of which 35 belong to both pencils. Their positions form a $6\times 6$ grid indexed by the pencil blocks through $x$ and $y$. At most one point occupies each intersection. Number the unique empty intersection $(0,0)$. The point $v$ is on the zeroth block through $x$ alone, and $u$ on the zeroth block through $y$ alone.

## Selecting the rows

Put $r=\sum_{z\in P}f_z$. All $24-r$ incidences with $P$ occur in the 21 exterior rows.

For regular $a$ and any distinct $t$ occurring together, the $d_t-1$ other blocks through $t$ must meet $N_a$ in distinct points. Thus $|N_a\cap N_t|\le 1+f_t$. In particular two regular points of $P$ cannot occur together because both miss $x$ and $y$. If $r=0$ this would force 24 distinct exterior rows. Hence $r\ge1$.

Retain a set $R$ consisting of

- ordinary rows containing exactly one point of $P$ and at most one of $u,v$,
- the possible exceptional row containing no point of $P$. Such a row contains both $u,v$, since it must meet $N_x$ and $N_y$.

At most one row contains both $u,v$. For every exterior row $i$,

$$
2\le |B_i\cap P|+\mathbf1_{i\in R}+\mathbf1_{\{u,v\}\subseteq B_i}.
$$

Summing gives $n=|R|\ge17+r\ge18$.

Let $e(R)$ count unordered disjoint pairs in $R$, and put $F=\sum_z\binom{f_z}{2}$. The total number of disjoint pairs among all 33 blocks equals $18-F$ by subtracting $\sum_z\binom{d_z}{2}$ from $\binom{33}{2}$. The number incident to the pencil at $x$ equals $9-r-f_u$. Indeed, for each block $i$ outside that pencil, the number of pencil blocks it misses is $|B_i\cap N_x|-1$, and the sum is $36-r-f_u-27$. The same formula at $y$ gives $9-r-f_v$. The unique empty grid intersection contributes one pair counted twice. Consequently

$$
e(R)\le 1+2r+f_u+f_v-F\le3+2r\le 2n-31,
$$

using $f\le1+\binom f2$ for nonnegative integers $f$.

## Finding a large class with a small cut

Group ordinary rows by their unique label in $P$. Delete this label to obtain each row's six-point chart on the 37 points. The exceptional row retains all seven points. Charts in the same class are disjoint. The cut of a class counts the disjoint pairs between that class and its complement in $R$.

A class of six covers 36 points, leaving one. An ordinary row from another class can miss at most one of the six rows, and then it contains the uncovered point. This happens at most once per other class. The exceptional row hits all six. Thus the cut is at most three.

Assume next that all four class sizes are at most five and that $c$ of them have size five. Then $c\ge n-17$, allowing for the exceptional row. Any two classes of size five have at most two disjoint pairs between them. Their two unions of charts each have size 30, intersecting in at least 23 points. Those points account for at least 23 of the 25 possible pairs because pairwise intersections have size at most one.

When $n=18$, we also have $c\ge3$. Indeed $r=1$, so $P$ consists of three regular points and one point $t$ of degree five. Since there are 23 incidences with $P$, some regular point $a\in P$ occurs with $t$. Then $N_a\cap N_t$ already contains $x,y$, saturating its bound of two. Each other regular point of $P$ misses $a$ and therefore must occur with $t$. These three distinct double incidences force a row with no point of $P$, consuming the pair $u,v$. For every regular label, its five rows avoiding $t$ now belong to $R$.

The sum $s$ of the cuts of the $c$ size-five classes satisfies

$$
s\le \min\{2e(R),e(R)+c(c-1)\},
$$

since only pairs between two such classes are counted twice. If every cut exceeded $n-15$ then $s\ge c(n-14)$. The following table lists the largest possible value of $\min\{4n-62,2n-31+c(c-1)\}-c(n-14)$ over the allowed $c$.

| $n$ | Allowed $c$ | Maximum |
|---|---|---|
| 18 | 3, 4 | −2 |
| 19 | 2, 3, 4 | −1 |
| 20 | 3, 4 | −3 |
| 21 | 4 | −6 |

Thus some class $D$ has size five or six and cut at most $n-15$. Delete rows outside $D$ until 18 rows remain. Whenever the cut is positive, delete a row incident to it. The final cut is at most three.

## Finite problem

Represent each chart by a tag and a word. A chart avoiding $u,v$ is the graph of a permutation avoiding $(0,0)$. The exceptional chart is represented by a permutation fixing zero with its $(0,0)$ point replaced by $u,v$. For a chart through $v$ alone, the five grid positions use every nonzero first coordinate exactly once and have pairwise distinct second coordinates. For a chart through $u$ alone, interchange the two coordinates. This gives $600+120+720+720=2160$ possible charts.

Let $T$ consist of the remaining $18-|D|$ charts. The necessary conditions are precisely the fields used in `GridSeed D T` together with $|D|\in\{5,6\}$.

- The two sets are disjoint and the charts belong to the specified catalogue.
- Members of $D$ are ordinary and pairwise disjoint.
- All distinct charts intersect in at most one point.
- At most three chart pairs across $D$ and $T$ are disjoint.
- In $T$, the intersection graph on ordinary charts is 3-colorable. Their three available labels provide the colors.

In $D$ there are at most five charts avoiding $u,v$, since each uses a different nonzero column at row zero. There is at most one chart through each of $u,v$. The zero-fixing permutations of the two grid axes preserve all five conditions. Hence one can enumerate representatives of $D$ by chart types and axis symmetries, then test the remaining charts. A non-3-colorable induced subgraph on any selected ordinary vertices already suffices for rejection.

## Lean references

| Result | Modules |
|---|---|
| Pencil intersections, row count and cost | `MixedGrid`, `MixedCount`, `MixedCost`, `FourCommon` |
| Cut and 18-row selection | `MixedCuts`, `MixedPressure`, `MixedTrim`, `MixedSelect` |
| Chart representation and coloring | `MixedChart`, `MixedEncoding`, `MixedLabels`, `MixedSeedBridge`, `GridSeed` |
| Permutation invariance and tag counts | `MixedRename`, `MixedCaps` |
| Soundness of the coloring test | `GridPaint`, `GridPaintProof` |

## Independent replay

Run `python3 -B GridReplay.py` with Python 3.10 or newer. Place the script beside the Lean modules, or one directory below them. It uses only the standard library. Its inputs are `MixedRows.lean` and the seven `MixedStage` files with the type labels in the table below. It checks the row catalogue against all 2,160 possibilities and computes intersections directly from point sets. The replay does not use the Lean search plans, numerical masks, or intermediate symmetry stages.

For a class of type $abc$, let $a$ count permutation charts avoiding $u,v$, $b$ charts through $v$, and $c$ charts through $u$. Every permitted class has $a\ge3$. The axis relabelings fixing zero act transitively on the 600 charts of the first kind. Fix the particular chart whose word is $(1,0,2,3,4,5)$ as an anchor. For each first-kind chart in a class, 24 pairs of axis permutations send that chart to the anchor. To see this, the first permutation fixes zero and must send the original preimage of zero to 1, leaving four freely permutable values. The second permutation is then forced.

The replay takes the union of these images for each representative. Two representatives belong to the same orbit exactly when they give the same lexicographically least anchored family. It checks these least families for distinctness, then compares the total number of anchored images with a separate recursive count of all disjoint classes containing the anchor. Equality proves coverage. Each anchored count gives the full count by multiplying by $600/a$, by double counting classes with a marked first-kind chart.

For each representative, discard charts meeting any member in at least two positions. Sort survivors into buckets by the number of members they miss. In each recursive call choose a least-cost available chart and branch on including it or removing it. Inclusion removes incompatible charts and reduces the cut budget by its cost. Prune when even filling the remaining slots with the cheapest available charts exceeds the remaining budget. The final coloring step is exact backtracking. It tries each used color that introduces no intersection, and one unused color when available, since unused colors are interchangeable.

| Type | Representatives | Anchored families | All families | Full choices of $T$ before coloring |
|---|---:|---:|---:|---:|
| 311 | 23,292 | 1,673,856 | 334,771,200 | 629 |
| 401 | 1,772 | 162,816 | 24,422,400 | 715 |
| 410 | 1,772 | 162,816 | 24,422,400 | 715 |
| 411 | 3,118 | 288,000 | 43,200,000 | 716 |
| 500 | 109 | 9,408 | 1,128,960 | 376 |
| 501 | 109 | 9,408 | 1,128,960 | 1,280 |
| 510 | 109 | 9,408 | 1,128,960 | 1,280 |
| **Total** | **30,281** | **2,315,712** | **430,202,880** | **5,711** |

The last column counts completions of the listed representatives. It does not quotient completions by the symmetries fixing their representative. All 5,711 fail the coloring condition. This independent enumeration shares the row catalogue and final representative lists with Lean. The orbit proof in Lean supplies coverage.

## Sharpness and controls

The abstract grid conditions permit 17 charts with three colors and cut one. They also permit 18 charts at cut zero when four colors are allowed. Both examples use the same six-member class $D$. The following table lists row indices in `MixedRows.lean`. The exceptional row has no color.

| Role | 17 charts | 18 charts |
|---|---|---|
| Distinguished class $D$ | 120, 267, 424, 599, 703, 2101 | 120, 267, 424, 599, 703, 2101 |
| Exceptional row | 11 | 11 |
| Color 1 | 151, 484, 2147 | 151, 382, 647 |
| Color 2 | 212, 528, 647 | 212, 300, 2147 |
| Color 3 | 344, 382, 675, 817 | 344, 528 |
| Color 4 | — | 447, 484, 675 |

The 18-chart example has no four mutually intersecting ordinary charts in $T$. Nevertheless chart 151 intersects every chart on the cycle $212,344,300,528,447,212$. The odd cycle requires three colors and its common neighbor requires a fourth. Searching only for four mutually intersecting charts would therefore miss this obstruction.

`GridExamples.lean` checks both configurations, the failure of three-colorability for the second example, and the absence of four mutually intersecting ordinary charts there. It imports `GridPaintProof` and `MixedRows`. After those modules have been built and their directories added to `LEAN_PATH`, run `lean GridExamples.lean` to check it separately. The examples describe charts, and no extension of either example to a 43-point packing is assumed.

The lemma `Packing43.Mixed.Examples.sharp` turns the finite exclusion into a maximum of 17 for arbitrary row counts. From any larger configuration it retains $D$ and takes enough remaining charts to reach exactly 18. Its hypothesis is exactly `Packing43.Paired.ExcludeGrid`. The separate module `GridSharp.lean` discharges the hypothesis using `Packing43.Mixed.noMixed` from `GridFinal` and prints the axioms of `Packing43.Mixed.Examples.maximum`.
