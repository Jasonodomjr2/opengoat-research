# The 81 complete plain-row arrangements cannot extend

For each of the 81 arrangements, every V point appearing in four plain rows fails a necessary condition. This check takes the supplied list as input. The completeness of the list is a separate step.

## Short contradiction

A point \(v\) of a V group appearing in four plain rows lies on its pivot line and those four rows. It therefore needs **two tagged lines**. They must use two different six-point sets after removing the tag. Using one set twice would repeat point pairs.

The four plain rows through \(v\) use one heavy point from each H group. In each H group they use three distinct low points as well. This leaves two lows in each group that have yet to occur with \(v\). In each other V group the rows use four distinct points, leaving two. A tagged line through \(v\) chooses five of these six groups and one of the two remaining points in each. There are just \(6\cdot 2^5=192\) choices. Discard each choice containing two points that already occur together in any plain row.

The Python program `direct.py` enumerates these choices by Cartesian products. For a point \(x\) it records the set of plain rows containing \(x\). Two chosen points can occur together only if their sets are disjoint. Across the 81 arrangements the six tested V points per arrangement give 486 tests. **466 had zero choices and 20 had one.** Every test fell short of the required two. This contradiction suffices.

## Additional check

The C++ program `complete.cpp` first validates plain-row incidences and degrees. Its graph on 20 low points and 18 V points joins points in different groups that have never shared a plain row. A possible tagged line after dropping its tag is exactly a six-clique for these local conditions. For each V point of plain degree four, the default test seeks two disjoint five-cliques in its neighborhood. All 81 arrangements fail this test.

Running with `--full` skips the neighborhood test and enumerates all six-cliques. For each tag, construct six disjoint cliques covering all 20 low points. A low point occurs in its pivot line and three plain rows. Since it needs three more lines and can appear at most once with each tag, it must appear for each tag. Every chosen clique uses three or four lows, so at any depth the number of uncovered lows must lie between three and four times the number of remaining cliques. Choosing the next clique through the first uncovered low point loses no solution. Ordering the tags by the index of the clique containing low point zero removes only relabelings.

Across all tags the search avoids reusing any pair. A point of plain degree \(d\) needs \(6-d\) tagged lines and can appear at most once per remaining tag. The search checks each count. On success, a separate check explicitly inspects all 46 blocks and point degrees before printing the witness. The full search also rejects all 81 arrangements.

The synthetic positive and negative cases in `selftest.cpp` exercise the clique and tag routines on artificial graphs. They make no assertion about an actual packing.

## Reproduction

Use one line of 120 space-separated integers per arrangement. For each of the 20 plain rows, in order by heavy group, give the three low indices (0–4) in increasing group order, skipping the row's own group, then the three V indices (0–5) in group order. In this directory, run

```sh
sh check.sh ../Acase/triples.txt > /tmp/case-a.out
diff -u checks.log /tmp/case-a.out
```

The script requires Python 3 and a C++17 compiler. A file path can be supplied for any case list in this format. The same checks on the second enumeration's `witnesses.txt` return the same log. The stand-alone C++ program returns 0 for no extensions, 1 for a checked witness and 2 for invalid or empty input.
