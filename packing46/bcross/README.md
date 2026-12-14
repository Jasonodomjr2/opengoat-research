# Central arrays as partial Latin squares

This is a separate enumeration of all possible 21-row anchor arrays. It uses only the degree conditions and the restriction on repeated pairs of anchors. Assignment to the seven groups through the pivot is tested later.

## From a core to a square

Each of the three coordinates has five possible anchors 0 to 4. A sixth symbol 5 means no anchor of this type in that row. This symbol appears at most once in a coordinate. Therefore no pair of coordinate values can occur twice, even if one is a blank. A 21-row core is exactly a 21-entry partial Latin square of order six with the requisite margins. The first coordinate gives a square row, the second a square column and the third a color in the cell. Each coordinate has one of two forms, up to permuting the five anchors.

- The degree sequence is (5,4,4,4,4,0) when all 21 plain lines meet the corresponding tag-pair line.
- The degree sequence is (4,4,4,4,4,1) when exactly one plain line misses it.

Conversely any partial Latin square with these margins has the required local properties. Multiple blanks on a single line are included.

## Exhaustion

For each of the six possible degree vectors on each of the first two axes, the program enumerates all occupancy patterns one square row at a time. It tries all subsets of the correct size, omitting exhausted columns and including every column that must be used in each remaining row. It compares all permutations of the five nonblank labels on each axis. These 8,520 labeled supports give eight representatives.

For every representative, assign colors to its 21 cells in row-major order. Within a square row or column, a color cannot repeat. The blank is used at most once and the other colors between four and five times. Require nonblank colors to be introduced in increasing order of first use. Since all five occur, each such assignment accounts for 120 full colorings of that fixed support. A prefix is rejected when too few cells remain to meet the five lower bounds.

The canonical key first minimizes the support bitmask, with bit 6i+j representing cell (i,j). Among all maps attaining that minimum it minimizes the ordered color sequence encoded as 21 octal digits. For each of the six permutations of the axes it uses every pair of permutations sending the resulting support to its smallest image. For each such pair there is a unique least renaming of the colors by order of first use. Therefore taking the minimum key and counting the maps attaining that key yields a complete orbit invariant and the exact stabilizer size. This computation identifies labelings, and makes no symmetry assumption on a possible full configuration.

## Checks

For every key the enumeration sums the support orbit size times 120 over the normalized colorings producing the key. This must equal the size of the full relabeling group, 6 × 120³, divided by the measured stabilizer. The program verifies that equality separately for every orbit. It also decodes every canonical key and validates the degree and pair conditions again. Finally it reads the other program's list and checks that its set of canonical keys exactly equals the one found here.

From this directory run `sh check.sh ../bshape/cores.txt`, or supply an alternate path to the 63-digit-per-line catalog. This requires GNU C++17, standard Linux shell tools and assertions enabled. The program writes a separate set of representatives in the same format to a temporary directory, compares its digest, and checks all counts. To retain the representatives, run

```sh
g++ -std=c++17 -O3 latin.cpp -o latin
./latin ../bshape/cores.txt > latin.txt
```

The 52,666 classes are divided into 123, 2,059, 16,248 and 34,236 according as the total number of blanks is 0, 1, 2 or 3. These are input classes for the remaining tests. The count alone gives no assertion of extendibility.
