# Independent check with six colors

This computation starts with the 21,601 central arrays represented by 25-digit keys. From this directory run `sh check.sh /path/to/cores.txt` using GNU C++17 with OpenMP, Python 3 and standard Linux shell tools. Keep assertions enabled. The script checks the sorted input digest, enumerates V columns, tests each of the resulting 81 witnesses for completion, and compares with the supplied logs. A run takes roughly ten seconds on two threads. The optional argument defaults to `../Aindependent/cores.txt`.

## Why the enumeration covers every V column

The 20 plain lines form four groups of five rows each. A point from a V group occurs in at most four plain lines, at most one in each row group. It has one line through the pivot, needs six more, and can be on at most three tagged lines, one per tag. Thus it occurs in three or four plain lines. Each V column distributes 20 incidences among its six symbols, so exactly two symbols occur four times and four symbols occur three times. Each row group omits one of the latter symbols.

Color the symbol missing from row group g by g and name the full symbols 4 and 5 in order of appearance in group 0. This gives a unique coloring for each partition. For row group g there are 120 permutations of the five available colors, reduced to 60 choices for group 0. The program records for each pair of row groups which choices can coexist. Two choices are compatible when each of their four shared colors lands on rows that share no H point. Intersecting the allowed-choice sets finds all compatible quadruples of permutations, hence all individual columns.

Between each pair of row groups the two shared H columns forbid two disjoint perfect matchings. Of the 25 row pairs, 15 remain, giving 90 allowed pairs over the six pairs of groups. Each V column uses exactly 24 pairs, four for each pair of groups. Store these as a 90-bit set. A triple is admissible exactly when its sets are pairwise disjoint. The code tests every unordered pair of columns. At the larger index it retains a list of earlier compatible indices, testing each new partner against all prior partners. Thus each compatible triple appears once. No orbit reduction by core automorphisms is made.

## Why the final obstruction suffices

The remaining 18 lines each need a tag and six ordinary points in distinct groups. The four heavy points are unavailable because they already share the distinguished line with the tags. Two of the six ordinary points cannot appear on a common plain line. In `verify.py` the support of an ordinary point is the set of plain lines containing it. For each possible omitted group, recursion selects one point in each of the six other groups with pairwise disjoint supports. This finds every possible ordinary six-set without needing to assign any tags.

No two tagged lines can use the same six-set since they would repeat a pair. The largest six-set count for any of the 81 witnesses is 12. Consequently none supplies the 18 distinct six-sets required to complete Case A.

## Input and witness format

The nonidentity cells of the central array are specified in order 13, 21, 32, 20, 30, each as five digits giving row-to-point images from 0 to 4. Each line of `witnesses.txt` gives 20 successive rows of six integers. The first three values of each row are the H low indices in ascending column order with its own group skipped. The last three are V colors in the three columns. The Python check inserts the heavy point, checks all plain pairs directly, verifies the core key, tests uniqueness under renaming V columns and their symbols, and checks the count for each central key. It also accepts an alternative witness file as its first argument and an optional counts table as its second. A counts table has the key followed by the number of single columns, unordered compatible pairs and unordered compatible triples.
