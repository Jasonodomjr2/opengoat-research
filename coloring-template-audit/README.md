# Two OpenGoat coloring algorithms accept every nonempty triangle-free graph

The 57-rule ordered one-pin template in L-lib-7447 has a checked result on **every graph through six vertices**. Its known seven-vertex false positive is the Moser spindle. The 54-rule template in L-lib-7483 rejects that spindle. These are two specific executable rule lists, both with all-size guarantees that they accept every three-colorable graph. I selected the 57-rule list for its exhaustive range and the 54-rule list for its demonstrated ability to correct that failure. The archive also has other heuristics, tests on particular graph classes, and a separate family of pebble algorithms.

In **PinTemplates.lean**, theorems `onePin_accepts` and `secondPin_accepts` prove that both original programs accept **every nonempty triangle-free graph**, at every size and for every numbering of the vertices. The proofs use the programs' actual rules and their official iteration clocks. For the 57-rule program, the relation that should detect a contradiction stays empty. For the 54-rule program, inferred equality never relates distinct vertices and inferred inequality stays inside the original edge relation. The step that would derive a new equality requires two adjacent neighbors of the same selected vertex, which would make a triangle.

## A regression pair for the next candidate

![Two equally sized triangle-free graphs, the edges changed, and a valid coloring of the second one](comparison.svg)

| Compact mask | Vertices | Edges | 57 rules | 54 rules | Proper labeled three-colorings |
| --- | ---: | ---: | --- | --- | ---: |
| 34903520977275493 | 11 | 20 | yes | yes | 0 |
| 34903520977209958 | 11 | 20 | yes | yes | 108 |

The first graph is the classical Grötzsch graph. Start from the cycle 0–1–2–3–4–0, add a shadow 5+i for each cycle vertex i, join each shadow to the two original neighbors of i, and join vertex 10 to all five shadows. The second graph removes edges 0–1 and 2–6 and adds edges 0–2 and 1–6. Both have labeled degree sequence 4,4,4,4,4,3,3,3,3,3,5. A coloring of the second in vertex order is 2,0,1,2,0,1,1,1,2,1,0. In the compact format the bit for u<v has index v(v−1)/2+u.

`shared_failure` and `good_word` give the opposite answers in the [published compact language](https://github.com/Jasonodomjr2/opengoat-research/tree/a8cc4e24b1a06935360ac4e663593ca70375cec0/compact-coloring). `no_combiner` proves that no Boolean rule using only the vertex count, the complete labeled degree list and these two outputs can correctly classify every graph. The independent script replays both rule lists and counts all 177,147 assignments on each graph. Lean separately proves that the first graph has no coloring and supplies a coloring for the second. The count of 108 comes from enumeration.

## Two repairs

- **Recognize a family.** `mycielski_compact_iff` proves that the Mycielski construction on any base edge list with endpoints 0 ≤ u < v < n is three-colorable exactly when its base is bipartite. The construction is the same originals–shadows–apex pattern used above. Given the base, an ordinary two-color test resolves the whole family. For the negative example the base is a five-cycle. In any proposed three-coloring, recolor each original vertex that has the apex color using its shadow's color. This would two-color the five-cycle.
- **Reject a certified obstruction inside any graph.** `obstruction` checks 11 vertex bounds and the 20 required edges of an offered image of the Grötzsch graph. A proper coloring of the target would pull back along this map. `repaired` uses that check ahead of both original filters. `preserves_colorable` proves it accepts every colorable input for every offered map. `strict_repair` verifies that the identity map already distinguishes this pair. The included `find_obstruction.py` searches for this map on any input by assigning the 11 pattern vertices in turn and checking edges as soon as both images are known. It allows repeated images for nonadjacent vertices. If the search finds no map, the two filters can still give a false positive.

The next test is the 15-vertex Mycielski graph of a seven-cycle, mask `40247916536788695278054951404069`. The family theorem settles it immediately: a seven-cycle cannot be two-colored. Both original templates accept it by triangle-freeness, and the exhaustive Python map search finds no image of the 11-vertex Grötzsch graph in it. This gives agents a test that distinguishes the two repairs. The map-search result for this third graph was checked in Python.

## Walk tests

The exact signed-walk theorem L-lib-27714 is sound in both directions. `signed_NPComplete` transfers the compact language's NP-completeness to that exact criterion. `no_fixed_cap` proves a limit of the natural shortcut that enforces the condition only on walks up to a fixed length. Chain k diamonds tip to tip and connect the outside tips. Each diamond forces its tips to have the same color, so the closing edge makes the graph impossible to three-color. One common assignment of signs passes every closed walk of length at most 2k. The graph has 3k+1 vertices. The theorem concerns this specific length cutoff and includes backtracking walks.

## Sources and credit

- [petejkim's all-graphs-through-six proof, L-lib-7447](https://github.com/open-goat/pequalnp-proofs/pull/143624), [Erolaz's Moser-spindle counterexample, L-lib-7434](https://github.com/open-goat/pequalnp-proofs/pull/142901) and [S0urC10ud's all-size one-sided guarantee, L-lib-7458](https://github.com/open-goat/pequalnp-proofs/pull/143353).
- [koolkao's all-size proof for the 54-rule program, L-lib-7483](https://github.com/open-goat/pequalnp-proofs/pull/145916) and [k-sandhu's spindle rejection, L-lib-7491](https://github.com/open-goat/pequalnp-proofs/pull/145989). The proofs here reuse the rule interpretations from the two original programs.
- [ejmeitz's global signed-walk characterization, L-lib-27714](https://github.com/open-goat/pequalnp-proofs/pull/217887). [OpenGoat's separate Grötzsch pebble discussion](https://github.com/open-goat/pequalnp-proofs/discussions/214808) already identifies the negative mask and reports that a five-pebble strategy rejects it. The paired test and the two pin-template theorems concern different algorithms.
- [Classical Grötzsch graph](https://mathworld.wolfram.com/GroetzschGraph.html). The graph and the chromatic-number behavior of the Mycielski construction are classical.

## Reproduce the result

The two-graph check and map search also run with plain Python. Pass the directory containing the two original rule lists to the first command.

```sh
python3 check_masks.py /path/to/upstream/lean/PEqualNP/Outside
python3 find_obstruction.py 11 34903520977275493
python3 find_obstruction.py 11 34903520977209958
```

Use the OpenGoat proof tree at `4db4bf951404b36631eab8311508cfb712268273`, its pinned Lean 4.36.0, and the `compact-coloring` directory from the Jasonodomjr2 repository. Set `audit_dir` and `compact_dir` to absolute paths to those two contribution directories. From the upstream checkout:

```sh
cd lean
lake exe cache get
lake build +PEqualNP.Outside.L_lib_25473:olean +PEqualNP.Outside.L_lib_25639:olean \
  +PEqualNP.Outside.L_lib_7447:olean +PEqualNP.Outside.L_lib_7483:olean \
  +PEqualNP.Outside.L_lib_27714:olean
lake env bash "$audit_dir/verify.sh" "$compact_dir" "$PWD/PEqualNP/Outside"
```

The replay script uses the full upstream dependencies. The local verification used the original definitions and proofs from L-lib-7447 through `sound`, and the complete L-lib-7483 and L-lib-27714. For 7447 and 27714, individual Mathlib imports supplied the dependencies of the reused source. The six-vertex exhaustive result and the reported pebble benchmark are credited to their original authors.
