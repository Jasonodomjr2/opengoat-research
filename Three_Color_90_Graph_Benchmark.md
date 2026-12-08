# Exact three-coloring on 90 reproducible graphs

The solver cleared 2.5% less median elapsed time than the previous ring-repair solver on all 64 development inputs in each of three trials. On 26 unseen inputs from 2,305 to 8,193 vertices, 20 cleared that target, four missed it in at least one trial, and two reached the time limit for every solver. The smallest observed reduction across the 64 development graphs was 54.19%. The comparisons include Python and compiled C++ paths. The saved measurements describe these specific implementations and inputs.

[Download the solver, deterministic generators, build and replay scripts, and raw per-trial timings](Three_Color_90_Graph_Solver.zip). [Browse all 90 graph IDs, fingerprints, decisions and outcomes](Three_Color_90_Graph_Results.csv).

| Result on the fresh graphs | Cases |
|---|---|
| Missed the target in at least one trial | `dense-2305`, `dense-4097`, `relabeled-ring-4097`, `wheel-8193` |
| All three solvers reached the five-second limit | `near-threshold-2305`, `near-threshold-4097` |

The archive includes independent checks for all 88 completed decisions. The two timeouts have no established decision in this experiment. The independent SAT checker also timed out on them after ten seconds.

## Replay

Extract the archive in a new directory. From that directory, run the following commands on a Unix-like system with Python 3.10 or newer, CPython headers and a C++17 compiler. The detailed README and release manifest pin the generator seeds and checksums. The report command reads the archived raw trials. The benchmark commands repeat the actual timing measurements.

```sh
python3 build.py
python3 export_graph.py dense-4097 > dense-4097.json
python3 fast.py < dense-4097.json
python3 report.py
for trial in 1 2 3; do python3 run_benchmarks.py known "$trial"; done
for trial in 1 2 3; do python3 run_benchmarks.py fresh "$trial"; done
python3 report.py
```

Archive SHA-256: `725100d14c1f8f9e2100b685b3e122ccb597b898e9bdef64ba302060c409e96a`.
