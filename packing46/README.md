# Seven-point packings on 46 points

> **Latest verification checkpoint (14 December 2026):** [Status and complete saved supplement](STATUS.md). Case A and the Case B central classification have compiler-assisted Lean checks; 34 Case B batches and the final assembly remain unverified. The original report below describes the earlier public snapshot; use the status page for the current verification boundary.

**Proposed result for review · 14 December 2026**  
The maximum number of seven-element subsets of 46 points, with no pair appearing twice, is 45. In coding notation this is A(46,12,7) = 45. Equivalently, there is no symmetric configuration with 46 points, 46 lines, and seven incidences at each point and line.

Start with [the seven-page paper](Packing46-Proof.pdf). This is a computer-assisted argument. The lower bound and the final local contradictions have Lean kernel proofs. Completeness of the geometric reductions, the enumeration and the translation of search output into certificates still rely on the mathematical argument and conventional software. No end-to-end Lean theorem, independent human review or claim of priority is supplied.

## What the searches found

| Location of the three missed points | Central representatives | Partial arrangements tested | Extendible |
|---|---:|---:|---:|
| A · all on one line | 21,601 | 81 | 0 |
| B · three distinct pair lines | 52,666 | 6 | 0 |

These labels refer to one carefully chosen point. Pages 2–3 prove that a suitable point must exist, even when the graph of uncovered pairs is disconnected. The counts of partial arrangements can include equivalent arrangements under further symmetries.

In Case B, six of the seven required lines through point 0 already appear in each of the six arrays. At most five of the nine remaining partners can go on its seventh line. Page 6 gives all six certificates. This step can be checked by hand.

## Quick checks

From this directory in a freshly extracted archive, use Python 3.12 and GNU coreutils. Keep assertions enabled in every program.

```sh
sha256sum -c SHA256SUMS
python3 lower.py
python3 last.py caseA/Acase/triples.txt bsecond/arrays.txt
python3 pivot/pivot.py
python3 btheory/pivot.py
```

The first Python check reads the 45 lines from the Lean source and checks all 945 pairs. The second reconstructs 28 or 31 prescribed lines and tries all seven-point candidates for a new line using only degrees and unused pairs. At least two points in every A arrangement and at least 23 in every B arrangement lack enough candidate lines. See [last.log](last.log). The last two programs check the determinant obstructions using exact arithmetic. These commands assume the lists of 81 and six inputs. To regenerate them use the full run.

## Reproduce both searches

Tested on Linux with Python 3.12, GNU C++ 14.2 in C++17 mode, OpenMP, 128-bit integers, standard shell utilities and pynauty 2.8.8.1. The extra orbit audit in bshape uses pynauty. Use a Python environment with that package installed. No Lean installation is needed for this step.

```sh
python3 -m pip install pynauty==2.8.8.1
sh check.sh > /tmp/packing46-run.log && diff -u Run.log /tmp/packing46-run.log
```

The default is four OpenMP threads. Set OMP_NUM_THREADS to change this. Scripts build in temporary directories and compare regenerated data against the included files or digests. A successful run ends with “All candidate lists, computational checks and expected counts agree.” An empty diff confirms agreement with the recorded run.

| Evidence | Where to inspect it |
|---|---|
| Existence of a suitable point | [Proof by modular arithmetic](btheory/Pivot.md) and [second, larger determinant search](pivot/README.md) |
| A · central arrays, three additional columns and terminal tests | [Case A package](caseA/README.md) and [direct line certificates](Astrength/README.md) |
| B · central arrays | [Projection and coloring method](bshape/README.md) and [partial Latin square method](bcross/README.md) |
| B · 259,649 groupings and six survivors | [Recursive partitions](bsecond/README.md) and [second coloring search](bcheck/README.md) |
| B · obstruction and additional tests | [Six certificates](bfinal/README.md) and [six input arrays](bsecond/arrays.txt) |

The two Case B counts before taking equivalence classes use different label conventions. The first places coordinates with omissions last and fixes every degree-five anchor. It counts 359,686,683,648 labeled arrays. The second permits every order and every anchor label. It counts 533,164,723,200. For t coordinates with omissions, multiply each count in the first method by binomial(3,t) times 5^(3−t) to get the second method's count. Both give the same 52,666 classes. The programs compare the classes themselves. Two implementations within the same project provide internal checks and share the same basic geometric reductions.

## Replay the Lean modules

Use Lean 4.36.0 with leanchecker and Lake. Each project includes its toolchain version. The following two checks need only the Lean distribution.

```sh
sh btheory/check.sh
sh caseA/Acase/lean/check.sh
```

The two direct incidence proofs use Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With Elan and network access for the dependencies, run from the package root

```sh
(cd bfinal/lean && lake update && lake exe cache get && lake env sh check.sh)
(cd Astrength && lake update && lake exe cache get && lake env sh check.sh)
```

The recorded checks used prebuilt dependencies. The scripts regenerate the input certificates and compile and replay the local modules in fresh directories. Each project has a Verification.log with the reported axioms. The two Mathlib projects include identical copies of Base46 and Bounds46 so they can be run separately.

| Lean result | Scope |
|---|---|
| `Packing46.exists45`, `Packing46.upper` | Explicit lower bound 45 and preliminary upper bound 46 |
| `Packing46.PivotArithmetic.all_signs_impossible` | Arithmetic contradiction for all sign choices given the determinant formulas |
| `Packing46.CaseA.Cover.no_completion` | No family of size 46 contains any of the 81 listed Case A subfamilies |
| `Packing46.CaseB.no_completion` | No family of size 46 contains any of the six listed Case B subfamilies |

The separate Case A mask proof supplies an additional obstruction. A formalization of the full result would also have to prove that any hypothetical family of size 46 gives a pivot, that the normalizations and searches exhaust the possible partial families, and that they contain the listed certificates after relabeling.

## Source and attribution

The paper can be rebuilt with `python3 build_pdf.py` using typst 0.15.2, ReportLab 4.4.9, PyMuPDF 1.26.6 and the Lato and Libertinus Serif fonts. The script compares the construction in the paper to the Lean data. PDF metadata and layout can vary with the environment. Verify the manifest before rebuilding.

Jason Odom (Jasonodomjr2) directed the project. ChatGPT developed the mathematical argument, software, formal checks and exposition. The [public cut inequality](https://github.com/Jasonodomjr2/opengoat-research/tree/11ec224408d9f149726f70bc93be0989c5f83dd3/configuration-cuts) is a separate result. Its timestamp concerns that inequality alone. The paper includes the special case needed here and links to the background literature. The package date records preparation for review.
