# Plain-row extension by recursive partitions

Run `sh bsecond/check.sh` from the package root. This audit uses the central list in `bshape/cores.txt`. If present, it also runs with the differently labeled central list in `bcross/latin.txt`. Use GNU C++17 with OpenMP, Python 3, and standard Linux command-line tools. Keep assertions enabled.

## Assigning anchors

Every anchor occurs on four or five of the 21 plain rows. Every ordinary point occurs on at least three because it is on its pivot line, lies on none of the two-tag lines, and can be on at most one singleton line per tag. Each of the seven groups through the pivot supplies six points whose sets of plain rows partition the 21 rows.

A group uses at most one anchor of each type. The sets of rows of anchors in the same group must be mutually disjoint. A pair of anchors can therefore occupy at most nine rows in that group, leaving at least twelve rows for four ordinary points. A triple of anchors must occupy exactly twelve rows. Single anchors always respect the analogous bound.

The routine `layout` starts each new group with the least unused anchor, then adds zero, one or two compatible anchors. This enumerates every partition into at most seven nonempty groups of anchors, removing the arbitrary choice of group names. Empty groups are appended if needed. The lower bound on the number of groups still needed follows from the maximum of three anchors per group. The partition count is 259,649 over 31,558 central arrays. Extra relabelings by automorphisms of the central array are permitted.

## Inserting ordinary points

Rows are vertices, adjacent initially unless already sharing an anchor. Groups are completed in order of increasing number of rows still needing an ordinary point in the group. In each such set of rows, a valid ordinary point corresponds to a clique of size at least three. At each step choose an uncovered row with fewest uncovered neighbors. Every completion contains a unique class through that row. The routines `fill` and `longer` enumerate all such cliques in increasing order of their remaining vertices. The bound on class size leaves at least three rows per remaining class. A vertex with fewer than two available neighbors is impossible. When only one class remains, all remaining rows must form a clique. Distinct classes in the group are disjoint, so we can defer removal of their edges until the group is finished. Deleting all of these edges before continuing to the next group prevents any two rows sharing two points. Restoring them enables the next branch.

The count after all seven groups is six. The counts at intermediate stages depend on the input labeling. The search does not use singleton-line filters. To see the count by core, supply the name of a fresh file as the sole argument of the compiled `search.cpp` executable. Its rows give the original 63-digit key, grouping count and final plain-array count.

## Check the final six by hand

In `arrays.txt`, the first 42 digits indicate point types from 0 through 2 for anchors and 3 for ordinary points. The second word gives 21 successive rows, each with one digit per group indicating which position within the group it uses. Number points consecutively from 0 to 41 and groups from 0 to 6, so global point number equals six times the group number plus the position. Row numbering begins at zero.

Anchor 0 occurs on plain rows 0, 1, 2 and 3. It needs another line with the tag absent from its two-tag line. That line must take five ordinary points from five different groups among groups 1 through 6. Every ordinary point appearing in the first four rows is forbidden. In all six arrays this blocks group 3 entirely and forces the unique eligible points in groups 1, 2 and 4. Two of these forced points already occur together on another plain row.

| Array | Forced pair | Row |
|---|---|---:|
| 1 | 10 and 26 | 12 |
| 2 | 16 and 26 | 4 |
| 3 | 10 and 26 | 8 |
| 4 | 16 and 28 | 8 |
| 5 | 10 and 28 | 12 |
| 6 | 16 and 28 | 4 |

The short script `forced.py` checks this table. Independently, `verify.py` validates the 21-row arrays and explicitly tries all possible singleton extensions of each anchor of plain degree four. It also works on the alternate arrays.
