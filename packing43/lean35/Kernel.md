# The exact maximum on 43 points

**Project direction by Jason Odom (Jasonodomjr2) · Local Lean 4.36.0 verification · December 13, 2026**

Jason directed the investigation and requested formal verification. OpenAI’s ChatGPT developed the proof arguments, wrote the search and Lean code, ran the checks and drafted this guide. Jason does not claim to have derived or independently verified the proofs. See [contributions and prior work](../../PACKING.md) for sources and the scope of the results.

A family of seven-element subsets of a 43-element set has at most **32** members if distinct members share at most one point. The [32-block example](../verification/packing32.csv) attains the bound. In coding theory this gives $A(43,12,7)=32$.

[Exact43.lean](Exact43.lean) is the entry point. The [local axiom report](Exact43.log) lists only `propext`, `Classical.choice` and `Quot.sound`. This proof has no remaining finite-search hypothesis. The 40 compiled evaluations from the [other proof](Native.md) are outside its dependencies. Both proofs share preliminary packing and array results. Independent review, priority, and OpenGoat acceptance are separate questions.

## Statements to check

| Theorem in namespace `Packing43` | Meaning |
|---|---|
| [`maximum`](Exact43.lean) | The greatest $m$ for which `HasBlocks m` holds is 32. |
| [`packing43_le32`](Exact43.lean) | The proposed 33-block obstruction, expressed with filtered cardinality. |
| [`A43`](Exact43.lean) | The largest binary code of length 43, minimum distance at least 12 and weight exactly 7 has size 32. |
| [`exact32`](Exact43.lean) | 32 blocks exist and 33 are impossible. For the precise separation-13 statement in [Packing43.lean](Packing43.lean), the estimate $N\le k+32$ holds and $N\le k+31$ fails. |

The packing quantifies over all indexed families on `Fin 43`. Distinct indices cannot give the same block because a repeated block would intersect itself in seven points. The [binary equivalence](Binary43.lean) proves that Hamming distance plus twice the size of the intersection equals the sum of the two weights. At weight seven this makes distance at least 12 equivalent to intersection size at most one.

## Reproduce the kernel proof

Use 64-bit Linux, Python 3.10 or later, and elan with the [pinned toolchain](lean-toolchain). Start in this directory, `packing43/lean35`. The first two commands need network access for mathlib, pinned by [lakefile.toml](lakefile.toml) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake update
lake exe cache get
lake env python3 verify43.py --jobs 3 --replay
```

The [runner](verify43.py) follows imports from `Exact43`, writes to `kernel-build` and checks the final axiom report. It compiles from source even if a previous build exists. The replay option additionally runs the Lean distribution's `leanchecker` on each module against its imports. Use fewer jobs to reduce peak memory. Allow substantial time for the finite reductions. All certificates are in the Lean sources. The C++ programs, native plugin and optional search scripts are unnecessary for this build.

- `python3 verify43.py --list` prints the [373 local modules](kernelOrder.txt) in dependency order.
- `lake env python3 verify43.py --replay-only --jobs 3` rechecks an existing build after comparing its recorded source and object hashes. Use a fresh build when the toolchain or dependencies have changed.
- Add `--also GridSharp --also SparseRootCut --also MixedStages` to the build command to include [nine supporting modules](supplementAudit.tsv) outside the main proof.
- Run `sha256sum -c SHA256SUMS` from the parent directory to check the distributed files.

The [per-module record](kernelAudit.tsv) gives SHA-256 hashes of the sources and the incremental replay status. The local build was done in stages. It used 128 previously checked sources from the [earlier build](README.md) and 245 modules added for the exact result. The earlier logs are [check.log](check.log), [check34.log](check34.log) and [audit.log](audit.log). Each replay checks the declarations of one module against its imports. A second [isolated check](isolated.log) compiled the distributed Exact43 source with only the 372 required local dependencies and the pinned libraries on the search path. Its theorem types and axiom report matched the original run. A clean source rebuild also reruns the elaboration and finite calculations.

## Where the proof turns

Assume there are 33 blocks. A point is regular if six blocks contain it. The blocks through the point form its pencil. Two points miss each other if no block contains both.

1. [DegreeSix.lean](DegreeSix.lean) bounds every point degree by six. [Bound13.lean](Bound13.lean) controls the arrays obtained by projecting along a pencil. In particular, among 24 projected rows at least 14 pairs disagree everywhere.
2. [Paired43.lean](Paired43.lean) uses these bounds and the earlier [structural argument](WeakSummary.lean). The key local requirement is to limit how many common missed points two regular points can have when one retains at least 21 rows. The proof reduces the obstruction to two finite exclusions, `ExcludeFive` and `ExcludeGrid`.
3. For five common misses, removing the marked rows leaves 15 permutation rows with at most six missed pairs or 16 with at most eight. [PureFinal.lean](PureFinal.lean) rules out both. [Split43.lean](Split43.lean) applies this result.
4. For four common misses, use **both pencils at once**. Their 35 intersection points form a six-by-six grid with one empty position. Two exceptional points accompany the gap. Of the 21 blocks outside both pencils, at least 18 survive. The [geometric argument](GridArgument.md) selects 18 with a distinguished class of five or six. At most three disjoint pairs cross from this class to the rest. The remaining ordinary rows must admit a three-coloring.
5. [MixedOrbit.lean](MixedOrbit.lean) proves that the [seven representative lists](MixedOrbit.md) cover every possible distinguished class. [GridFinal.lean](GridFinal.lean) combines this with the finite exclusions for all 30,281 representatives. The [certificate guide](Verification.md) explains how the two searches prove each rejection. [Exact43.lean](Exact43.lean) closes the contradiction and restricts any larger family to 33 blocks.

The two-pencil argument preserves information that the original single-pencil search discards. Thus the kernel proof resolves the packing question without certifying every abstract Boolean calculation in the earlier 40-case proof. [SparseRootCut.lean](SparseRootCut.lean) separately excludes starting triple 16 by a transversal argument. The [40 original case files](caseOrder.txt) and [compiler audit](verifyCases.log) remain available for comparison.

## Tests of the grid restriction

The three-color condition matters. [GridExamples.lean](GridExamples.lean) verifies a 17-row example using three colors and an 18-row example needing four, even though the latter has no clique of four among the ordinary rows outside the class. [GridSharp.lean](GridSharp.lean) proves 17 is the exact maximum for the abstract grid constraints. These configurations concern the projection and need not extend to packings.

An optional independent enumeration uses the same row catalogue and representative lists, with its own intersection and coloring calculations.

```sh
python3 -B GridReplay.py
```

It admits the two controls and reaches 5,711 completions before the coloring test. Every one fails that test. See the [saved output](GridReplay.txt). Counts from this search differ from the certificate tree counts because the pruning and branching rules differ. Regeneration matched 162 search files and 38 symmetry files byte for byte. The optional procedure is described in [Verification.md](Verification.md) and [MixedOrbit.md](MixedOrbit.md).
