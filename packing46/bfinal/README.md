# Why the six Case B arrays cannot extend

The input here is `../bsecond/arrays.txt`. The enumeration proving that it suffices to test the listed arrays is separate.

## Eleven lines suffice for each contradiction

Assume a family of 46 seven-point lines on 46 points has no repeated pair. Each point is on at most seven lines, since each appearance requires six different partners. Counting all 322 incidences gives exactly seven through every point.

Choose a point with six lines already prescribed through it. Those lines cover 37 points, leaving nine outside. A seventh line through that point needs six members from those nine. **If five other prescribed lines avoiding the point cover all nine, the seventh line is impossible.** Each of the five lines can meet the seventh in at most one point.

In all six arrays, use point 0. Number the seven pivot lines 0 through 6, the three double-tag lines 7 through 9, and the 21 plain rows 10 through 30 in file order. The six prescribed lines through point 0 are 0, 7, 10, 11, 12 and 13 in every array. These are certificates for all six arrays.

| Array index | Nine points still outside | Five prescribed lines covering them |
| ---: | --- | --- |
| 0 | 10, 17, 20, 26, 32, 35, 38, 40, 42 | 22, 16, 5, 6, 8 |
| 1 | 11, 16, 20, 26, 32, 34, 37, 39, 42 | 19, 14, 5, 6, 8 |
| 2 | 10, 17, 20, 26, 32, 35, 37, 39, 42 | 18, 24, 5, 6, 8 |
| 3 | 11, 16, 20, 28, 31, 35, 38, 39, 42 | 14, 17, 9, 28, 5 |
| 4 | 10, 17, 20, 28, 31, 34, 38, 39, 42 | 21, 16, 27, 5, 8 |
| 5 | 11, 16, 20, 28, 31, 35, 37, 39, 42 | 19, 14, 5, 6, 8 |

In `lean/Cover.lean`, the theorem `Packing46.CaseB.forbidden_cover` proves the eleven-line obstruction for any such family, including the deduction that a seventh line must exist through the center. In `lean/Certificates.lean`, the theorem `Packing46.CaseB.no_completion` excludes all six explicit eleven-line subfamilies from every such family. The kernel checks that each certificate covers all 46 points with the required incidence at its center. The script `lean/generate.py` extracts the certificates from the 31 prescribed lines per array. Its data conversion and the search that found the six arrays are outside Lean. Changing the array order or coordinates can change the certificates.

The general degree argument comes from `Bounds46.lean` and `Base46.lean` in the earlier 46-point research package. Both files are included unchanged. To reproduce with Lean 4.36.0, the pinned Mathlib and its compiled dependencies, run these commands from this directory.

```sh
cd lean
lake update
lake exe cache get
lake env sh check.sh
```

The check script regenerates the certificates, compares them with the included Lean source and log, compiles all four proof modules afresh, and replays each using leanchecker. The recorded run used prebuilt Mathlib dependencies.

## Independent singleton check

The full text input has two words per line. The first gives the types of the 42 points in the seven groups through the pivot, with point number equal to six times the group number plus the within-group index. Type i from 0 to 2 is an anchor on the double-tag line missing tag i. Type 3 is an ordinary point. The second word contains 21 consecutive rows of seven indices, each 0 to 5. Use point numbers 42 to 44 for tags and 45 for the pivot.

An anchor on four plain lines also lies on its pivot line and double-tag line. Its one remaining line must be a singleton with the missing tag. It must contain five ordinary points in different groups from one another and from the anchor. In each of the other six groups only two points have avoided that anchor on the plain lines. There are therefore at most six times two to the fifth, or 192, choices to test. The five chosen ordinary points cannot occur together in pairs on any plain line.

The Cartesian-product check in `direct.py` tested the 90 required anchors across six arrays. In three arrays six anchors had no candidate, and in the other three eight had no candidate. One failed anchor would suffice in each array.

The C++ program validates the input and by default tests each anchor locally. The `--full` mode bypasses the filter and builds exact choices of lines. Each tag has one slot for each of its four-row anchors and an empty-anchor slot when there are only four such anchors. Candidate ordinary points in a slot form a clique in the graph joining pairs in distinct groups with disjoint plain-row supports. The search enforces disjointness within a tag, forbids all previously used pairs, and meets every remaining point demand. Every tested array has an empty slot, so no backtracking is needed in these instances. A successful result would be rechecked by constructing all 46 lines and counting every intersection and point degree.

Run from this directory with Python 3 and GNU C++17.

```sh
sh check.sh ../bsecond/arrays.txt > /tmp/case-b-finish.log
diff -u checks.log /tmp/case-b-finish.log
```

The same counts result from `../bsecond/altarrays.txt`. The self-test exercises positive and negative examples on artificial data for the suffix routines. The standalone `finish.cpp` takes the arrays on standard input and exits with 0 if all fail, 1 if it finds an extension, and 2 on input error. The search that establishes input completeness is documented separately.
