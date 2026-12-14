# The central arrays in Case B

## Reduction

Fix a point $p$ among 46 points covered by 46 seven-point lines, with no point pair repeated. Every point lies on seven lines by the maximum-degree bound and the average. A line therefore meets precisely 42 other lines and is disjoint from three. Suppose the three points $t_0,t_1,t_2$ missed by $p$ have their three pairs on distinct lines. Write $L_i$ for the line through the two tags different from $t_i$. Each $L_i$ contains five more points, called the anchors of part $i$. No anchor belongs to two parts, since those two lines already meet at a tag.

The seven lines through $p$ give seven groups of six other points. The $15$ lines containing just one tag come in three families of five. The remaining $46-7-3-15=21$ lines are plain rows. Each $L_i$ uses five of the seven groups, since two of its anchors in one group would repeat a pair. It is therefore disjoint from two lines through $p$. Among all other lines it can miss only one more, so at most one plain row lacks an anchor of part $i$.

An anchor lies on its line through $p$ and on $L_i$. Its only possible additional line containing a tag is one of the five lines with $t_i$, and at most one such line is possible. Thus the anchor occurs in four or five plain rows. If all 21 rows meet $L_i$, the five anchor frequencies are $5,4,4,4,4$. If one row misses $L_i$, they are all four.

An array is an unordered set of 21 triples, one triple per plain row. The three coordinates identify the anchors used in each part. Within any coordinate, digits 0 through 4 denote its five anchors, and digit 5 denotes an omission. The degree-five anchor, if present, has label 0. Thus the frequencies, including digit 5, are either $(5,4,4,4,4,0)$ or $(4,4,4,4,4,1)$. Order the coordinates so the ones with omissions come last. The plain rows have no repeated pair of anchors precisely when the projection onto each pair of coordinates has 21 distinct cells. This uses the fact that the omission symbol occurs at most once per coordinate. Several omissions may occur in the same triple.

The enumeration uses these conditions only. It does not yet assign anchors to the seven groups through $p$ or attempt to place other points. It allows relabeling the anchors inside each part, permuting the three parts and reordering the plain rows. All those relabelings preserve extendibility, regardless of the symmetry group of a putative configuration.

## Enumeration by proper edge colorings

`cores.cpp` first generates the two-coordinate projections, viewed as binary six-by-six matrices with the specified row and column sums. Within each class of equal row sum it suffices to put the rows in order of increasing binary mask. A lookup table stores all degree-preserving ways to return any labeled matrix to its selected representative. There are respectively 1, 2 and 3 matrix classes as the number of omissions in those two coordinates goes from zero to two.

The cells of a selected matrix are colored by the third coordinate, with no color repeated in a row or column. Each color has the prescribed frequency. The search introduces equal-frequency colors in order of first appearance, leaving the absent marker and any degree-five anchor fixed. At a complete coloring, the program tries all orders of coordinates respecting the chosen frequency profiles. For each order it uses all saved projection maps, then renumbers the third coordinate by first appearance. It keeps the least pair consisting of the chosen matrix mask and the resulting sorted triples. Equal keys represent exactly the allowed relabelings.

Each line of `cores.txt` concatenates the 21 triples in lexicographic order without separators. The label 0 is a genuine anchor. The label 5 is the only blank.

| Number of omitted positions | Labeled arrays under the conventions above | Classes |
|---:|---:|---:|
| 0 | 5,419,008 | 123 |
| 1 | 270,397,440 | 2,059 |
| 2 | 10,914,048,000 | 16,248 |
| 3 | 348,496,819,200 | 34,236 |
| Total | 359,686,683,648 | 52,666 |

## Coverage audit

`audit.py` checks each array directly. It creates a graph with separately colored classes of three part vertices, fifteen anchor vertices and twenty-one plain-row vertices. Each anchor is adjacent to its part and the rows containing it. Colored graph isomorphism is exactly the allowed equivalence. The row triples are distinct, so there are no extra permutations of rows that fix all anchors. With $t$ omissions, the label group has order

$$
(4!)^{3-t}(5!)^t (3-t)!t!.
$$

The program checks that all canonical graph certificates differ. For each representative it divides the group order by the automorphism count from nauty. Summing these orbit sizes gives the number of labeled arrays covered by the list.

Independently it generates **all** labeled two-coordinate matrices by choosing row neighborhoods, with no ordering restriction. Colored graph certificates group these projections into classes. In each class, a third-coordinate coloring amounts to selecting disjoint matchings of the prescribed sizes in the bipartite graph. A cached recursion chooses each color in turn, recording the occupied edge set. This counts all labeled colorings without the first-appearance convention. Multiplying these counts by the matrix class sizes and summing gives the same totals as the orbit calculation in every profile. This verifies coverage of the specified central arrays, conditional on the reduction and the ordinary software used.

## Reproduction

Run `sh check.sh` with GNU C++17, standard Linux shell tools, Python 3 and pynauty 2.8.8.1. The C++ enumeration alone needs no third-party packages. To generate a new list from this directory, use

```sh
g++ -std=c++17 -O3 -Wall -Wextra cores.cpp -o /tmp/coresB
/tmp/coresB > /tmp/coresB.txt
python3 audit.py < /tmp/coresB.txt
```

The script compares both logs and verifies the sorted-by-profile representative file. Keep assertions enabled.
