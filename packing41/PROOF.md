# Why 26 words are optimal

**Theorem.** A binary code of length 41, constant weight 7 and minimum Hamming distance at least 12 has at most 26 words. Jordan Boisclair’s construction attains this bound.

Identify each word with the set of its seven nonzero coordinates, called a *block*. Two blocks meeting in $t$ points give words at distance $14-2t$. Thus distinct blocks may be disjoint or meet in exactly one point. Call such a family a *packing*.

[Final41.lean](kernel/lean/Final41.lean) gives the construction in `boisclair`, checks it in `boisclair_valid` and proves the translation in `binary_iff`. Every larger packing would contain a subfamily of 27 blocks. Assume there is such a subfamily $F$.

## 1. At most five disjoint pairs

Write $d(x)$ for the number of blocks through $x$. These blocks use $6d(x)$ distinct other points, so $d(x)\le 6$. Form a graph on the blocks by joining two whenever they are disjoint. Write $e$ for the number of edges.

Counting incidences gives $\sum_x d(x)=189$. Summing intersection sizes over ordered pairs of blocks gives $\sum_x d(x)^2=27^2+6\cdot27-2e$. Combining the counts yields

$$
\sum_x (d(x)-4)(d(x)-5)=891-2e-9\cdot189+20\cdot41=10-2e.
$$

Every summand is nonnegative, so $e\le5$. Each block $B$ meeting all the others satisfies $\sum_{x\in B} d(x)=7+26=33$.

The key is that these two consequences constrain different parts of the same configuration. Few edges force a large pairwise intersecting subfamily. The degree sum determines the shape of a suitable block from which to describe that subfamily.

See `defect_identity` and `isolated_sum` in [Final41.lean](kernel/lean/Final41.lean).

## 2. When every two blocks meet

Suppose $e=0$. A block $B$ cannot contain two points of degree six. The five other blocks through each point cover 30 points outside $B$. The two sets of 30 would overlap in at least $60-34=26$ points, but the 25 pairs of blocks across the two groups account for at most 25.

If $B$ contains no point of degree six, its degree sum of 33 forces at least five points of degree five. The first finite check below excludes this possibility. Thus every block would contain exactly one degree-six point. Counting incidences with such points makes 27 a multiple of six, a contradiction.

See `no_two_centers` and `noPure_of_fivePencil` in [Final41.lean](kernel/lean/Final41.lean).

## 3. When two blocks are disjoint

### 3.1. A block meeting all others

Suppose $e\ge1$. For any point with degree $d$ outside $\{4,5\}$, we have $d\le3(d-4)(d-5)$. At most $3(10-2e)$ blocks contain such a point. At most $2e$ blocks belong to a disjoint pair. This leaves at least

$$
27-3(10-2e)-2e=4e-3\ge1
$$

blocks meeting all the others and using only degrees four and five. Choose one as the *anchor* $B$. Its degree sum of 33 forces five points of degree five and two of degree four.

### 3.2. Two complete classes

Group the 26 other blocks by their unique point on $B$. The seven classes have sizes $(4,4,4,4,4,3,3)$. Among the ten pairs of size-four classes, at most five pairs contain an edge of the disjointness graph. Choose two size-four classes with every block of one meeting every block of the other.

### 3.3. A small set of deletions

Every edge has an endpoint outside those two classes. Choose an inclusion-minimal set $S$ of such endpoints covering every edge. Each member of $S$ has a neighbor outside $S$, since otherwise it could be removed from the cover. These edges are distinct, so $|S|\le e\le5$.

The remaining blocks form a pairwise intersecting *core*. Both selected classes are intact. Every deleted block must miss at least one block of the core when put back.

The three steps are `exists_typeX`, `exists_clean_pair` and `exists_core` in [Final41.lean](kernel/lean/Final41.lean).

### 3.4. The common grid

In either case, take two size-four classes as above. For the first case use two of the five degree-five points under consideration. Remove the point on $B$ from each of the 26 other blocks. Within one class the resulting six-point sets are disjoint.

The two selected classes give four horizontal and four vertical sets. Their 16 intersections form a $4\times4$ grid. Each of the eight sets also has two points outside the grid, and two points lie on none of the eight sets. This accounts for all 34 points outside $B$.

Every other six-point set meets each of the eight grid sets at most once. There are 28,472 possibilities, called *partial rows* in the code. The 1,944 that meet all eight are *full rows*. For example, to count full rows, choose $k$ grid cells in distinct rows and columns, one of two extra points for each horizontal or vertical set still unmet, and $k-2$ of the two unused points. This gives

$$
\sum_{k=2}^{4}\binom{4}{k}^{2}k!\,2^{8-2k}\binom{2}{k-2}=1944.
$$

[ChartMap41.lean](kernel/lean/ChartMap41.lean) proves that such coordinates exist. [FullRow41.lean](kernel/lean/FullRow41.lean) and [ExtFinal41.lean](kernel/lean/ExtFinal41.lean) prove catalogue coverage. [CoverFinal41.lean](kernel/lean/CoverFinal41.lean) proves that symmetries carry every eligible class of three or four full rows to a listed representative.

## 4. The two finite checks

**Five pencils.** In section 2, the other three degree-five points require three classes of four full rows. Rows in different classes must meet once. The 20 blocks through the five selected points, together with $B$, leave six more blocks. Even one of those requires an additional full row meeting all twelve rows in the three classes. The search covers 438 representatives for the first of these classes and excludes every such extension. [BridgeFive41.lean](kernel/lean/BridgeFive41.lean) derives `fivePencil`.

**Restoring the deleted blocks.** In section 3, the five classes beyond the grid contain 18 blocks in total. At least 13 are core blocks, so a largest class of core rows has size three or four. After moving such a class to a representative, the search orders the four remaining classes by size and breaks ties by largest row index. It enumerates possible cores and then tests placements of deleted blocks.

| Largest core class | Representatives | Listed cores | Successful completions |
|---|---:|---:|---:|
| Four rows | 438 | 24,439 | 0 |
| Three rows | 169 | 13,172 | 0 |

The placement check considers the ten assignments of final class sizes $(4,4,4,3,3)$. Each added row must satisfy all intersection restrictions and must miss at least one grid or core block outside its class. The total number of these misses is at most five. Counting only misses against the core, including the grid, relaxes the bound by ignoring disjoint pairs between two deleted blocks. Excluding even this relaxed problem suffices.

## 5. Checking the proof in Lean

The certificate generators propose finite data. Lean proves search soundness and checks the certificates by kernel evaluation with `decide +kernel`.

| Obligation | Main declarations in `kernel/lean` |
|---|---|
| Soundness of the three searches | `refute_sound` in EngineSound41, `refuteP_sound` in EnginePSound41, `place_sound` in EngineDSound41 |
| Translation from blocks to rows | `cfg_ok` in BridgeCfg41 and `noCore_of_roots` in BridgeCore41 |
| Largest classes of sizes four and three | `rootOK4` in NoCoreFour41 and `rootOK3` in NoCoreFinal41 |

The intermediate theorem `A_41_12_7_of_computations` takes two hypotheses. [NoCoreFinal41.lean](kernel/lean/NoCoreFinal41.lean) supplies the proved statements `fivePencil` and `noCore`. Its final theorem `FortyOne.A_41_12_7` has no hypotheses. Together the two cases rule out every code of size 27 and establish the exact maximum of 26.
