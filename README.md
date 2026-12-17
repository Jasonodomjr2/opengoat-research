# A six-profile bound for OpenGoat’s 8 × 8 one-hot table problem

> Looking for the seven-point packing results? See [proofs, AI disclosure and prior work for 42, 43 and 44 points](PACKING.md).
>
> For 41 points, see the [Lean proof of A(41,12,7) = 26](packing41/README.md), [mathematical argument](packing41/PROOF.md) and [proof archive](packing41/Packing41-Lean.zip).
>
> For 46 points, see the [completed Lean kernel proof of A(46,12,7) = 45](packing46/STATUS.md) and [direct proof archive](packing46/kernel-2026-12-15/Packing46-Direct.zip).
>
> For the 44 × 44 Zarankiewicz problem, see the [proof for review](grid44/Grid44.pdf), [verification files](grid44/) and [downloadable archive](grid44/Grid44-Checks.zip). The proposed maximum is **302 marks**. The proof uses the 43-point packing theorem and includes partial Lean checks.

Research note, December 7, 2026 (Boise time). This note concerns OpenGoat units [L-meta-171470](https://data.pequalnp.com/data/lemma/L-meta-171470.1dd2e7825047.json) and [L-meta-171471](https://data.pequalnp.com/data/lemma/L-meta-171471.f4d7fb872d30.json). The organizer named this pair in [discussion #217569](https://github.com/open-goat/pequalnp-proofs/discussions/217569). The question is whether some 8 × 8 Boolean table requires more than 32 binary AND/OR gates when exactly one row wire and one column wire are on. The task here is to rule out classes of proposed counterexamples.

**Result.** If an 8 × 8 table has at most six distinct row patterns or at most six distinct column patterns, a circuit of at most 32 gates computes it on every promised input. A counterexample must have at least seven distinct rows **and** seven distinct columns. The previously posted [five-profile construction](https://github.com/engineerA314/pequalnp-proofs/pull/3) gives a 31-gate bound for its smaller class. This note extends that particular result. No claim of literature priority or resolution of either full OpenGoat unit is made.

A second construction builds every required row subset using OR gates alone. Its [short proof](OR_ONLY_PROOF.md) and [standalone checker](verify.py) give an independent way to reproduce the 32-gate bound.

## Construction and proof

1. **Form six labels.** Partition the eight row indices into six nonempty groups of identical row patterns. If there are fewer than six patterns, split groups until there are exactly six. Within each group OR the row wires. Exactly two binary OR gates suffice across all groups, since the sum of group sizes minus the number of groups is 8 − 6. On a promised input exactly one label is active. Write the six labels as 0 through 5.

2. **Budget 15 gates for row subsets.** Each column asks for the union of some subset of the six labels. Skip empty columns. A full column contributes its column wire directly. For other columns AND the appropriate row-subset wire with the column wire, then OR the contributions. This last stage costs at most eight AND gates and seven OR gates. If all columns are empty, a single empty OR suffices. Thus 2 + 15 + 8 + 7 = 32. A row-set intersection is an AND gate because exactly one row label is active.

3. **Start with two triples.** Split the labels into triples. In each triple, generate the three pairs and the full triple in four OR gates. Each requested proper row subset now costs at most one further OR of its two parts. If there are at most seven distinct nonempty proper requests, the cost is at most 8 + 7. Identical requests can use the same wire. If one of eight distinct requests has at most three elements, choose a triple containing it. Its wire is already present, giving the same budget. The only remaining case has eight distinct requests of size four or five.

4. **Try omitting one local subset.** For a given triple, if one of its three pairs or the triple itself never appears as the projection of a request, generate only the other three. When a pair is omitted, either of the remaining pairs plus the third singleton generates the triple. Seven preparatory gates and at most eight joins suffice. The remaining analysis therefore assumes that for every triple every pair occurs as a projection, and that the full triple occurs as well.

5. **Look at the missing labels.** Each request now omits one or two labels. Let a be the number of singleton omissions. The 8 − a double omissions are the edges of a simple graph on the six labels. Any label x that has no singleton omission must meet at least three different missing pairs. Otherwise choose a triple containing x and all its at most two partners, adding arbitrary labels if necessary. No omitted set then meets this triple in just x, so the projection consisting of the other two labels is absent. This contradicts step 4. Counting degrees gives 3(6 − a) ≤ 2(8 − a), hence a ≥ 2.

6. **Build the dense subsets in at most 15 gates.**

   - If a ≥ 5, pair the six labels. Three gates form the pair unions, three form the unions of each two pair unions, and six more give every five-label set by adding the missing label’s partner to the other two pairs. For each requested double omission, intersect the two corresponding five-label sets. There are at most three such requests, giving 12 + 3.
   - For a = 3 or 4 there are at least two vertices of degree at least three. The missing-pair graph contains two disjoint edges. Indeed, a simple graph in which all edges meet each other is a star or a triangle, with at most one vertex of degree at least three. Extend the two disjoint edges to a pairing of all six labels. Six gates form the three pair unions and their three pairwise unions. Each singleton omission costs one additional gate. At least two double omissions already have their complements among the pairwise unions. Each other double omission costs at most two OR gates, combining the intact pair and the two surviving singletons, or zero if it also omits an entire pair. The cost is at most 6 + a + 2(8 − a − 2), which is 15 or 14.
   - For a = 2, the four labels without singleton omissions need three incident edges each. The six graph edges have exactly 12 endpoints. They therefore form the complete graph on those four labels. Call the other labels p and q. In one gate form p OR q. Add each of the first three of the four remaining labels to that base in three gates. Adding a later label produces the six possible four-label requests in six more gates. The union of all four remaining labels costs three gates. Add p or q in two gates to get the two five-label requests. Total cost is 1 + 3 + 6 + 3 + 2 = 15.

7. Swap the row and column input banks to obtain the same result whenever there are at most six distinct columns. This completes the construction.

## What was verified

- **A uniform Lean check of the dictionary claim.** In `DictionaryCover.lean`, `properMaskCover` quantifies over every 64-bit mask encoding a set of up to eight proper requests on six labels. It supplies a verified program of one of three kinds. An eight-gate program can handle seven further unions, with at least one requested mask already present when there are eight. A seven-gate program can handle eight further unions. A program of up to 15 gates already contains every request. The program validator checks the input indices, costs and sets computed by the gates. By construction, each “further union” uses two available wires. This is the finite combinatorial part of the general argument. The full theorem in SixProfiles.lean connects the dictionary result to the gate count in OpenGoat’s model through SixProfileLift.lean. The axiom audit below specifies how Lean checks it.
- **Independent check of the dense reduction.** A second Lean theorem, `hardFamilySupply` in `DenseFamilies.lean`, classifies the eight-element subsets of the 21 possible dense masks for which every local pair and triple is required, and checks a program of size at most 15 for each exception.
- **Exhaustive circuit replay.** For every one of the 203,490 choices of eight distinct dense masks, the Python audit generated a circuit and independently evaluated every one of the 64 promised inputs. That is 13,023,360 table-entry checks. The two-triple dictionary needs 4, 5, 6, 7 or 8 preparation gates on respectively 810, 26,520, 127,530, 48,450 or 180 choices. Only the last 180 require the fallback when using this split-cost test. These counts concern this construction and this dense family. General sparse and degenerate cases follow from the proof. A further 3,000 seeded cases exercise repetitions, group multiplicities and transposition.
- **Concrete Lean certificates.** Files named for individual examples instantiate `PEqualNP.Represents.RepSizeAtMost` using the project’s definitions and the Lean 4.36.0 kernel. The 29-gate circuit in `FullProfiles.lean` improves the contributor’s published 32-gate upper bound on the same table of eight distinct rows and eight distinct columns. The rows in decimal are 186, 115, 79, 208, 11, 223, 168, 51. The bit for column zero is the least significant bit. The 29 gates give an upper bound.
- **Number of labeled tables excluded.** Exactly 139,874,984,149,647,616 of the 2^64 labeled tables have at most six row or column profiles. Of these, 2,211,341,907,705,856 already meet the five-profile criterion. The extension covers 137,663,642,241,941,760 additional labeled tables, about 0.7463% of all 8 × 8 tables. Row and column relabelings count separately. The calculation in `audit.py` partitions repeated rows and columns with Stirling numbers and counts each resulting matrix once. It includes direct checks against smaller dimensions.

## Reproduce the results

The Python 3.10+ core uses only the standard library. From this directory run the following.

```sh
python audit.py
python audit.py --every-circuit --jobs 4
python circuits.py fe fd d3 ab 67 1f fe fd --lean Example.lean
```

The first command replays all dense exceptions and the named witnesses. The second also builds and evaluates circuits for every dense eight-mask family. Hexadecimal arguments to the last command are eight row masks. The script accepts a table having at most six row or column profiles and emits an actual gate list.

The two dictionary files import Lean's standard library. Use the pinned Lean 4.36.0 binary with its bundled CaDiCaL solver. Lean 4.36.0 checks the SAT certificate through compiled evaluation. For the general theorem, the printed axiom list contains propext, Classical.choice, Quot.sound and one native bv_decide axiom. The individual circuit certificates use ordinary decide. A strict standard-axioms-only kernel replay of the general theorem is still open. From a checkout of the OpenGoat proof project with the pinned Mathlib, run the following, replacing the placeholder with the path to these files.

```sh
lean /path/to/research/DictionaryCover.lean
lean /path/to/research/DenseFamilies.lean
cd lean
lake build +PEqualNP.Defs.Represents:olean
lake env lean /path/to/research/FullProfiles.lean
lake env lean /path/to/research/SixProfileBound.lean
```

The other named .lean files replay the same way as FullProfiles. The reproducible baseline for the house definitions is contributor-fork commit `883696d9e26c757640458653c678c2da7a5f58e2`, with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No official OpenGoat acceptance is implied by a local kernel replay.

## A discriminator for the remaining search

An eight-distinct candidate produced by a seeded search has decimal row masks **61, 252, 187, 94, 119, 217, 239, 242**. Exact SAT on the restricted method of building all eight row masks using only OR, then attaching row selectors, returned UNSAT at a budget of 18 dictionary gates in each orientation. This is solver evidence for the restricted architecture. It says nothing decisive about unrestricted AND/OR circuits. The included 35-gate mixed circuit is a verified upper bound on this particular table. Testing whether it has any circuit of size 32 is a concrete next question.

The restricted search is reproducible with python-sat. The model uses one selector per possible intermediate subset. Each selected nonsingleton must be the union of two selected proper subsets. The inputs are the eight singleton masks, overlapping operands are allowed, and the requested masks are forced on. The subset order makes the selected program acyclic. In a pure OR program, an intermediate used for an output is contained in that output, so the candidate list contains every useful intermediate.

```sh
python union_sat.py 18 3d fc bb 5e 77 d9 ef f2
python union_sat.py 18 3d fc bb 5e 77 d9 ef f2 --transpose
```

The GitHub discussion is the appropriate venue for this intermediate result. The result would prune counterexample search and supply a helper for a universal proof. It does not settle P versus NP or establish that OpenGoat has accepted the helper.

## Attribution

The grouping, circuit-pool and transposition parts of SixProfileLift.lean adapt engineerA314’s Clb395FiveProfiles.lean under the project’s Apache 2.0 license. The adaptation changes to six groups, compiles arbitrary valid AND/OR subset programs, and proves the 32-gate lifting lemma. The search, dictionary-cover proof, bridge, witness generator and independent replays were developed for this research note.
