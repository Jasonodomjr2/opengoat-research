# A proposed exact value for the 44 by 44 Zarankiewicz problem

Research note for independent review, 14 December 2026.

The claim is that the largest number of marks in a 44 by 44 grid with no four marked corners of an axis-aligned rectangle is 302. Rows and columns need not be consecutive. Read Grid44.pdf for the argument, including the definitions of h, E, F, p and q.

Jasonodomjr2 directed the project. OpenAI's ChatGPT developed the argument, wrote the code and prepared this note. The construction uses R. D. Baker's elliptic semiplane. The contribution proposed for review is the upper bound. Priority and independent review remain open.

## Quick check

In this directory run the following command with Python 3.10 or newer. It uses only the standard library.

```sh
python3 check44.py
```

The script reconstructs the 45-point design, removes an incident row and column, and compares the result with matrix44.csv. The CSV has 44 rows and 44 entries per row without headers. The script checks all pairs of distinct rows and columns. It also checks the three numerical inequalities over the relevant finite ranges and enumerates necessary conditions from the paper. Its final candidate before using symmetry is (h, E, F, q) = (7, 7, 7, 4). The last comparison checks the numbers 30 and 35 from the proof. See check44.log for the expected output.

## Lean checks

The included files pin Lean 4.36.0 and a Mathlib revision. With Git, Elan and an internet connection, run the commands below from this directory. Obtaining the Mathlib cache can require several GB.

```sh
lake update
lake exe cache get
lake env lean -j1 Witness44.lean
lake env lean -j1 Algebra44.lean
```

- Witness44.lean establishes Rect44.lower. It proves that 302 marks are possible by providing the 44 row supports with column indices starting at zero, counting entries and checking pairwise intersections.
- Algebra44.lean establishes Rectangle44.pointwise, Rectangle44.small_q and Rectangle44.impossible. These prove the pointwise estimates, a bound on q and the contradiction from the hypotheses stated in the file. The accompanying Lean logs show the axiom reports from local checks.
- The [43-point packing theorem](https://github.com/Jasonodomjr2/opengoat-research/blob/67a6cd69ace3258c265514ddee104bd0fb337934/packing43/lean35/Exact43.lean) is a separate prerequisite. See its [verification guide](https://github.com/Jasonodomjr2/opengoat-research/blob/67a6cd69ace3258c265514ddee104bd0fb337934/packing43/lean35/Kernel.md) and [project credits](https://github.com/Jasonodomjr2/opengoat-research/blob/67a6cd69ace3258c265514ddee104bd0fb337934/PACKING.md).

The deduction of the numerical hypotheses from an arbitrary matrix remains a written proof. This includes deletion and trimming, double counting, the bound on h, summing the estimates, transposition and the sharpened inequality for q = 4. These files do not yet establish an end-to-end Lean theorem excluding 303 marks.

## References and file integrity

- R. D. Baker, [An elliptic semiplane](https://doi.org/10.1016/0097-3165(78)90082-1), 1978.
- A. E. Brouwer, [Bounds for constant weight codes](https://aeb.win.tue.nl/codes/Andw.html), entry A(45,12,7).
- [Construction data and implementation for the packing project](https://github.com/Jasonodomjr2/opengoat-research/blob/67a6cd69ace3258c265514ddee104bd0fb337934/packing43/verification/construct.py).

On systems with GNU coreutils, run `sha256sum -c SHA256SUMS` to verify the files as distributed.
