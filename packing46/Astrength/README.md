# A direct Lean obstruction for the 81 Case A arrays

Each of the 81 enumerated partial families is impossible to extend. The kernel proof uses the points and lines themselves. It does not need to assume a particular shape for the lines that remain to be added.

## Why five cliques suffice

Suppose that a family of 46 seven-point lines on 46 points repeats no pair. Each point lies on seven lines, since each of its appearances requires six distinct partners and the total number of incidences is 322.

Choose a point a with five prescribed lines through it. These lines cover 31 points including a. Each of the two further lines through a needs six of the remaining 15 points.

A clique here is a set of points such that every pair already occurs on a prescribed line avoiding a. Different pairs may have different witnessing lines. A new line through a meets any such clique in at most one point.

For each of the 81 arrays, we give at most five cliques covering at least 14 of the 15 remaining points. If one point b is left over, at most one new line through a can contain b. Otherwise the pair a,b would occur twice. Thus some new line through a must take six points from at most five cliques. This is impossible.

Our certificates cover all 15 points in 74 arrays and 14 points in seven. One certificate uses four cliques and the others use five. Empty sets pad the list of cliques to five. When all 15 points are covered, any b distinct from a works.

## Formal result

- `CliqueCover.lean` proves the general obstruction, `Packing46.CaseA.Cover.forbidden`. The five prescribed lines through a are stored as U, the five cliques as V, and the prescribed lines witnessing their pairs as W.
- `CliqueCases.lean` gives the explicit subfamilies and proves `Packing46.CaseA.Cover.no_completion`. No linear family of 46 seven-point lines on 46 points contains all the prescribed lines in any one of the 81 certificates. The kernel checks the cover and the witnesses for every clique pair. Only 14 to 19 of the 28 prescribed lines are needed for each contradiction.
- `Base46.lean` and `Bounds46.lean` provide the basic definitions and the two degree and intersection counts. They are unchanged from the earlier 46-point research package.

The exhaustive search producing the 81 partial families and their translation into the displayed subfamilies remain outside Lean. The reproduction script checks the translation by rebuilding the source and comparing it with the supplied data in this folder. The mathematical implication from each displayed subfamily to nonexistence of an extension is kernel verified.

## Input and checking

The file `arrays.txt` is a copy of `Acase/triples.txt` from the Case A archive. Its SHA-256 digest is `5ee4e7be45424ad185552a6f17a11a492f651aeaceebfdd09773eb69b2839332`. Each line lists 20 rows of six symbol indices. Insert symbol 5 in column floor(r/5) of row r to recover the seven entries. Points have numbers six times their column plus their symbol. Lines 0 through 6 consist of a column and point 45. Line 7 is the special line on points 5, 11, 17, 23, 42, 43 and 44. Lines 8 through 27 are the recovered rows. The line numbers used in each certificate appear in `CliqueCases.log`.

Each record in `choices.json` consists of the chosen center a, the point b and the five cliques. The generator takes all prescribed lines through a and looks up a witnessing line for each clique pair, then recreates the exact Lean inputs. The file preserves the original choices when several covers would work. The script also runs an independent search using a deterministic tie order with `--search`. The newly found covers may differ from the recorded ones. Python checks that these also suffice. Lean verifies the recorded ones.

To rerun with Python 3, Lean 4.36.0 and the pinned Mathlib revision, work in this folder.

```sh
lake update
lake exe cache get
lake env sh check.sh
```

The script regenerates the certificates, compares them against the Lean source and line indices, compiles all four modules in a fresh output directory and replays each with leanchecker. The recorded run used prebuilt Mathlib dependencies. No finite search plugin or native decision procedure is used in the Lean proof.
