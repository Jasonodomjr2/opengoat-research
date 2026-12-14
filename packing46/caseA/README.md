# The 46-point packing problem · Case A

**Computational result, 14 December 2026.** If 46 seven-point lines on 46 points use every pair at most once, no line contains all three points missed by any one point. Interchanging points and lines gives the dual statement. In particular, the three lines disjoint from any given line cannot all pass through one point.

The proof uses a finite search. The two implementations were developed during the same AI-assisted research session. Their agreement is an internal check. Independent human review and an end-to-end Lean proof remain outstanding. The general cut inequality has a [separate public record](https://github.com/Jasonodomjr2/opengoat-research/tree/11ec224408d9f149726f70bc93be0989c5f83dd3/configuration-cuts). The Case A argument does not depend on it.

## Read the proof

1. [The reduction](Amath/CaseA.md) shows how any solution in Case A yields a central array, three further columns, and 18 tagged lines. The argument requires no assumptions about triangles or symmetry.
2. [First search](Acase/README.md) enumerates the central arrays up to relabeling and extends them by disjoint families of row pairs. [Second core search](Aindependent/README.md) uses closed walks between permutations. [Second column search](Vcheck/README.md) uses compatible colorings. Each route gives the **same 81 partial arrangements** after relabeling the three V groups and the points in them. There may still be equivalences under automorphisms of a core. The count 81 is the number retained for testing.
3. For each tag, the six tagged lines must use each of the five low points of group H0 exactly once. Five different lines are needed to do that, so exactly one line of that tag omits H0. Erasing the tags from these three lines gives three distinct six-point sets. Any repetition would repeat a pair. Each set must choose one point from each other group with no two on a common plain row.
4. The [terminal Lean check](Acase/lean/Terminal.lean) and [81 inputs](Acase/lean/Witnesses.lean) show that at most **one** such choice is available in each arrangement. In 71 cases there are zero and in ten cases there is one. Each input encodes six lists of 20-bit supports. A bit records occurrence on one plain row. The lists have distinct masks within each group, so a tuple of masks specifies a unique choice. The generator checks this. The predicate `Fits` defines a choice recursively, accumulating the bitwise union of the masks already used. The theorem `included` proves every such choice is enumerated. The theorem `terminal_unique` states that any two fitting tuples for any listed input coincide. The Lean kernel checks the universal statement on those inputs. Translating the geometry into this predicate, generating the inputs and proving the list exhaustive rely on the argument and programs outside Lean.

A second contradiction is particularly short. Across all seven choices of the group to omit, even the best arrangement has just **12** possible six-point sets. It needs **18**. The count ignores possible conflicts between the new lines, so it is an upper bound. Further checks use [degree constraints and an exact completion search](Acomplete/README.md) and [the transposed central array](Amath/Dual.md).

## Reproduce

On Linux, use Python 3.10 or newer, GNU C++17 with OpenMP and 128-bit integer support, and Lean 4.36.0 with its standard library and leanchecker. Keep assertions enabled. In a fresh copy run

```sh
# Check the manifest from the top-level package directory.
sh check.sh > /tmp/caseA-run.log
diff -u Search.log /tmp/caseA-run.log
sh Acase/lean/check.sh > /tmp/caseA-lean.log 2>&1
diff -u Acase/lean/Verification.log /tmp/caseA-lean.log
```

The two scripts use temporary build directories. The first builds both enumerators, compares the complete lists, expands the representatives to check coverage, checks every per-core count and re-creates the Lean input. The second re-creates it again and compiles and replays the two Lean modules. Timing and memory limits differ by machine. There is no Mathlib dependency for this terminal check.

## Scope

This section concerns Case A. The full proof addresses Case B, where all three pairs of missed points occur on three separate lines. The argument here alone does not require that all those pairs occur. See the [combined proof](../Packing46-Proof.pdf) for the argument excluding 46 lines.

Jason Odom (Jasonodomjr2) directed the research. ChatGPT developed the mathematics, code, formal checks and exposition. No claim of priority, external review or adoption is made.
