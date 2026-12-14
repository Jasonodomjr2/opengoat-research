# First enumeration

Use the notation in [the reduction](../Amath/CaseA.md). Each off-diagonal block gives a permutation $P_{ij}$ from row indices in $R_i$ to low-point indices in $X_j$. Composition is right to left. A relabeling changes coordinates independently in each of the eight groups.

## Fixing labels

Regard the row groups and the low groups as eight vertices. The cells $01,02,03,12,23,31,10$ form a spanning tree. Choose labels in the first row group and carry them along the tree, making every tree permutation the identity. The remaining freedom within groups is to conjugate all permutations by the same permutation. Write the other five entries as

$$
(A,B,C,D,E)=(P_{13},P_{21},P_{32},P_{20},P_{30}).
$$

Rows in different row groups share two low columns. They cannot agree in both. Comparing group 0 with groups 1, 2 and 3 forces $A,B,C$ to have no fixed point. Comparing 1 with 2 forces $AD$ to have no fixed point. Comparing 1 with 3 forces $C^{-1}E$ to have no fixed point. Comparing 2 with 3 requires $D(x)$ and $E(B(x))$ to differ for every $x$. Those are all six comparisons.

There are 44 fixed-point-free permutations of five labels. They have cycle type 5 or 3+2. The first loop in `core.cpp` uses a least representative for each type of $A$ and enumerates $B,C,AD,C^{-1}E$ freely before testing the last comparison. This visits $2\cdot44^4$ candidates. The `minimal` test tries all 24 simultaneous group permutations and restores the tree labels. Among the conjugations for each group permutation, only those minimizing the first entry can minimize the tuple. The program keeps a tuple exactly when no smaller one is found. At no stage is the unknown configuration required to have an automorphism.

The extra check in `../Aindependent/expand.cpp` starts from the 21,601 retained keys and **undoes the reduction**. For each it tries all 24 group relabelings and all 120 choices of the initial row labels in the second tree. The first five steps of a closed walk there are encoded by five neighbor indices in base 44. The last step returns to the specified start. Hence different walks have different indices. A bitmap counts 60,708,460 distinct valid walks. An independent total is the sum of the squares of the counts of three-step walks from the identity to each permutation, by reversing the second half. It is the same number. Thus the supplied representatives cover every walk, without trusting the minimality test.

## Extending the plain rows

In `extend.cpp` the 20 rows are vertices. The 90 available pairs are indexed as bits in a 128-bit integer. The program chooses two disjoint four-row cliques as an unordered pair. It then chooses a clique of three rows missing group 0, another missing 1, then another missing 2. The remaining triple has to miss group 3, and its compatibility is checked. This generates each partition once.

Each column uses 24 row pairs. Two columns can coexist exactly when their pair masks are disjoint. For each first column, scan the later compatible columns. Each new partner is compared to every previously encountered partner. If they too are compatible the three columns form a candidate. This tests every unordered triple once.

The columns of `counts.txt` are the central key, number of four-cliques, number of single columns, number of compatible unordered pairs, and number of compatible unordered triples. `triples.txt` encodes the 81 arrays as described in [the color enumeration](../Vcheck/README.md). The comparison script orders the V columns by the row classes they induce, relabeling their omitted-group counts consistently.
