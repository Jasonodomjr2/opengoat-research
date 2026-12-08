# Early conflict learning recovered one 640-vertex timeout

The previous unified three-coloring solver timed out on all three targeted graphs at five seconds. The frozen revision solved **midrange-n640-d4.7-s1** in **2.16, 2.42 and 2.77 seconds** on one CPU. The accompanying certificate assigns colors to all 640 vertices. An independent edge checker verified all 1,476 edges.

| 640-vertex target | Previous solver, three five-second trials | Frozen early learner | Early clause learner with odd-cycle discovery disabled |
|---|---|---|---|
| midrange-n640-d4.7-s1 | Three timeouts | 2.16, 2.42, 2.77 s | 1.48, 1.33, 1.53 s |
| blind-n640-d4.7-s0 | Three timeouts | Three timeouts | Three timeouts |
| blind-n640-d4.7-s1 | Three timeouts | Three timeouts | Three timeouts |

With the time limit extended to 60 seconds for one separate paired run, the previous solver found a coloring in 7.17 seconds and the revised solver did so in 2.28 seconds. Both produced the same YES decision. Early clause learning was sufficient to reach the five-second target on this input. The added odd-cycle discovery rounds cost time here.

## Fresh graphs

Source and seed hashes were frozen before generating the 30 scored inputs. **0 of 30** cleared a 2.5% elapsed-time reduction in every trial against the immediately preceding solver. **22** had full paired timings and missed that rule, and **8** timed out on both solvers in all three trials. On fresh-n640-d4.7-s0, the previous solver's median was 11.76 ms and the frozen learner's median was 143.75 ms. This is an instance-specific recovery with a substantial regression on a different 640-vertex graph.

In the secondary replay, the early clause learner with odd-cycle discovery disabled cleared the same rule on **1 of 30**. Its full breakdown is 8 both timed out, 21 miss, 1 pass. Per-graph times and failures from both variants are included.

[Reproduction archive](Three_Color_Early_Learning.zip) · [Per-graph results](Three_Color_Early_Learning_Results.csv) · [Verified 640-vertex coloring](Three_Color_640_Coloring.json) · [Standalone Python checker](Verify_Three_Color_640.py)

## What changed

The predecessor is the exact unified three-color solver from the 152-graph experiment. Its small-frontier depth-first search could spend 32 million visits before switching algorithms. The frozen new version keeps all existing quick graph checks, then uses a budget of 512 visits for frontiers up to 13 machine words. If that budget expires, it enters the learning stage on the previously computed core of minimum degree three. Larger frontiers retain the prior incremental SAT path.

A vertex subset assigned color zero must be independent. Its complement must be bipartite. For up to three rounds an incremental SAT solver proposes an independent subset. When a breadth-first traversal of the complement encounters an odd cycle, the search adds a clause requiring some vertex of that cycle to take color zero. Every proper three-coloring uses all three colors on an odd cycle, so the clause is necessary. A bipartite complement gives an immediate coloring. Otherwise the same CaDiCaL instance keeps the learned information, adds variables and constraints for the remaining colors, and completes the exact search. A successful assignment is checked on the core. The separate certificate checker restores peeled vertices and checks the original graph.

The original bit-mask depth-first loop still has no internal clause database. This change puts a learning stage early in the solve, after the short depth-first prefix. The control takes the same early switch and runs the same general conflict-driven clause learner with zero odd-cycle discovery rounds. The comparison on the recovered graph isolates the cost of that discovery stage.

## Experimental design

- Three development targets were the previously timed-out 640-vertex random inputs at target mean degree 4.7. Four development configurations combined three or twelve discovery rounds with two vertex orderings. The frozen primary configuration used three rounds and original vertex order. The other three configurations timed out on all three targets in their screening runs. Source hashes and the holdout seed are in freeze.json.
- An early harness import resolved to an older Python solver. The run was discarded, the solver import was given a unique name, and both module paths are now checked. A new, disjoint holdout seed was derived before scoring. No results from the discarded run enter the tables.
- The 30 fresh graphs comprise 24 new random inputs and six new structured inputs. Six of the random inputs are 640-vertex graphs at mean degree 4.7. The structured families include relabeled rings, random two-trees and triangle-free obstructions at 2,047 and 8,193 vertices. The secondary control was replayed on exactly the same holdout. That replay is a secondary comparison on reused inputs.
- The benchmark compares against the immediately preceding solver, rebuilt against the same CaDiCaL archive. Each solver used one pinned logical CPU. The two solvers in a pair ran sequentially, and the three trials used fresh processes. Other experiments could run on different CPUs of the host. The tested host used CPython 3.12.16, GCC 14.2.0 and CaDiCaL 2.1.2 on Linux x86-64.
- Timings include input conversion, preprocessing and decision, using monotonic elapsed time. They exclude graph generation, compilation and external verification. Fast cases use six alternating, calibrated timing blocks per trial. Slower cases use one timed decision per solver per trial. The cutoff is five seconds per decision. CPU time for the first call is logged separately. A pass requires at least 2.5% less time in every trial for that input. A baseline timeout supplies a five-second lower bound. Both-solver timeouts remain in the denominator.
- results/per_graph.csv is the primary per-graph score, with every timing and timeout. results/direct/per_graph.csv contains the secondary comparison. The individual trial files give raw measurements. The learned column counts exported CDCL clauses of at most 64 literals. The cycles column counts odd-cycle clauses discovered for the first color. results/ablation.csv gives the controlled target comparison. results/extended_target.csv gives the separate 60-second-budget run. results/accuracy.csv documents the independent checks; the verified target coloring is in results/recovered_coloring.json. Graph fingerprints identify the labeled inputs.

## Reproduce

For the recovered graph alone, download the published JSON coloring and Verify_Three_Color_640.py. Run `python3 Verify_Three_Color_640.py Three_Color_640_Coloring.json` to regenerate the graph from its seed and check all edges. This takes only the Python standard library.

Use Linux with CPython 3.12, its development headers, a C++17 compiler and GNU make. The reproduction archive includes the complete previous release and the upstream CaDiCaL source with its license. Extract the archive and run the commands below from its top-level directory. Run benchmark replays in a separate copy to preserve the supplied CSV files.

```sh
sh build_all.sh
python3 check_witness.py
python3 run_case.py midrange-n640-d4.7-s1
python3 run_case.py midrange-n640-d4.7-s1 --prior
sh replay.sh
```

To regenerate the actual coloring, run `python3 check_witness.py --generate`. To reproduce the auxiliary long run, use `python3 extended_target.py`. The native solver and the learning stage tested in isolation both matched exhaustive coloring on all 33,868 labeled graphs through six vertices and on 800 additional seeded small graphs. These are executable correctness checks and finite timing measurements.
