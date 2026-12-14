# Case A core count by closed walks

From this directory run `sh check.sh` with GNU C++17, diff and sha256sum. It rebuilds the representative list and checks both its digest and the count log. To write a new list use the command at the top of `walks.cpp`. This audit covers the core only. Equivalence allows independent relabelings inside the eight groups and simultaneous permutation of the four group indices. It does not identify a core with its transpose.

## Derivation

Let $P_{ij}$ map the five row labels in group $i$ to the five point labels in group $j$ for $i\ne j$. Think of each permutation as labeling an edge between a row group and a point group. The seven cells $01,02,03,10,20,30,12$ form a spanning tree on the eight groups. Fix labels in the first row group, then follow the tree and label each new group so its incoming edge is the identity. This gives a unique normalization after the initial labels are chosen. The remaining freedom is simultaneous conjugation by a single permutation of five symbols.

In these coordinates inspection of the six pairs of row groups gives exactly the condition that consecutive permutations in the following sequence disagree at all five positions.

$$
I, P_{13}, P_{23}, P_{21}, P_{31}, P_{32}, I
$$

In order the comparisons correspond to row-group pairs 01, 12, 02, 23, 03 and 13. For example groups 1 and 2 both use an identity in column 0, so equal labels must have different images in column 3. Within a row group each used column is a permutation, so distinct rows never coincide there.

The sequence is a closed walk of length six at the identity in the graph on 120 permutations where disagreement everywhere gives an edge. Each vertex has 44 neighbors. The program independently computes the total number of these walks by six steps of matrix-vector multiplication starting at the identity.

## Enumeration and output

During walk generation the algorithm retains a prefix only if it is lexicographically least under simultaneous conjugation. The next comparison need only use the stabilizer of that prefix. Each complete representative with stabilizer size $h$ accounts for $120/h$ labeled walks. Their combined weight matches the independent count of 60,708,460. There are 506,077 representatives before permuting the group indices.

To obtain the output key the program tries every simultaneous permutation of the four group indices. It then normalizes on the output tree $01,02,03,12,23,31,10$ and takes the least tuple of the remaining entries over conjugations and group permutations. For a fixed group permutation only conjugations that minimize the first entry can attain this minimum. Each of the resulting 21,601 keys is printed as five concatenated permutations in the order $P_{13},P_{21},P_{32},P_{20},P_{30}$. Digits are zero-based and give the images of labels in order. Each key's weight is the number of input tree-normalized walks it represents. By orbit-stabilizer this divides $24\cdot120$, allowing computation of the stabilizer distribution reported in `walks.log`.
