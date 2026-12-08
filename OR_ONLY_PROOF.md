# Six distinct row or column patterns suffice for a 32-gate circuit

**OpenGoat · L-meta-171470 / L-meta-171471 · Jasonodomjr2, with Codex**

Every 8×8 Boolean table with at most six distinct rows or at most six distinct columns has a fan-in-two AND/OR circuit of size at most 32 in OpenGoat's one-hot representation. Exactly one of the eight row inputs and one of the eight column inputs are true. Wires may be reused. Any counterexample to the 32-gate cap therefore has at least seven distinct rows **and** at least seven distinct columns.

This extends engineerA314's 31-gate result for at most five distinct rows or columns. The argument below is a constructive mathematical proof with a Python circuit checker. The companion [Lean file](SixProfileBound.lean) proves the six-profile circuit bound using the verification assumptions recorded in [the axiom audit](axiom-audit.txt). The unrestricted 8×8 question remains open in this work. [Original OpenGoat discussion](https://github.com/open-goat/pequalnp-proofs/discussions/217569) · [Five-profile proof](https://github.com/engineerA314/pequalnp-proofs/pull/3)

## Where the 32 gates go

Suppose there are at most six row patterns. Partition the eight row indices into exactly six nonempty classes of identical rows, splitting equal classes if necessary. Two binary OR gates suffice to make all six class indicators, since merging eight inputs into six classes takes exactly two joins. Each column is now a subset of the six labels. A column containing every label can contribute its column wire directly, and an empty column can be omitted.

The lemma below constructs all requested nonempty proper subsets with **at most 15 more OR gates**. Intersect each with its column wire, then take the union of the column terms. This costs at most eight ANDs and seven ORs. The total is at most **2 + 15 + 8 + 7 = 32**. The all-zero table uses the AND of any two different row inputs. Swapping the row and column inputs proves the column version.

## The 15-OR lemma

Let the six singleton indicators be free. Split them into two triples. In each triple, all three pairs and the full triple take four ORs. After this preparation, any requested subset costs at most one OR to join its two nonempty pieces. The initial budget is thus 8 + 8 = 16. The following alternatives always save at least one gate.

- **A repeated, empty or full column.** At most seven distinct nonempty proper masks need to be joined.
- **A column of weight one, two or three.** Choose a triple containing that column's entire support. The mask is already present in this block.
- **An unused pair in a triple.** If a two-element subset of a triple never occurs as the intersection of a requested mask with that triple, omit that pair. The other two pairs and the full triple cost at most three ORs.

Only eight distinct columns of weight four or five remain. Write their complements as singleton marks and the edges of a simple graph on the six labels. Let D consist of the d labels without a singleton mark. There are 6 − d marks and d + 2 edges.

If v in D has at most two neighbors, choose two other labels x,y containing all its neighbors. In the triple {v,x,y}, the pair {x,y} never occurs as a projection. Such a projection would require a complement containing v and avoiding x,y. There is no singleton mark at v, and every edge at v meets {x,y}. The unused-pair saving applies.

We can now assume every vertex in D has degree at least three. Counting degrees gives 3d ≤ 2(d + 2), so d ≤ 4. More precisely, the degree sum on D is at most (d + 2) + binomial(d,2), since only edges internal to D can count twice. This rules out d = 2 and d = 3.

- **d = 0 or d = 1.** There are six or five marked singletons, respectively. Choose a perfect matching of the six labels containing one of the missing pairs. Prepare the three matched pairs and their three pairwise unions in six ORs. Every requested five-set takes one more OR. The four-set complementary to the chosen matched pair is already available. Each other four-set either is also available or consists of a matched pair and two singletons, costing at most two ORs. When d = 0 the cost is at most 6 + 6 + 2 = 14. When d = 1 it is at most 6 + 5 + 4 = 15.
- **d = 4.** All six edges must lie in D and form its complete graph. Call the two marked vertices a,b and the other four c,d,e,f. Write juxtaposition for union. Prepare ab, cd, ef, cdef in four ORs. Then acdef and bcdef cost two more. The six four-sets all contain ab. Build abcd and abef in two ORs, then abc and abd in two more. Appending e or f to each of these last two triples builds the final four masks in four ORs. Total, 14.

These alternatives exhaust all columns and establish the lemma without relying on enumeration.

## Reproduce the check

Run `python3 verify.py` with Python 3.10 or later. It constructs actual circuits for all 203,490 unordered families of eight distinct weight-four/five columns on six labels, expands to eight physical row inputs, and evaluates every gate on the 64 promised row-column choices. The analytic argument above covers arbitrary label placements, repeated rows and columns, and the remaining column weights.

| Construction used | Dense families |
| --- | ---: |
| Two triples | 203,310 |
| Three matched pairs | 165 |
| Four-vertex complete graph | 15 |
| **Total** | **203,490** |

The largest circuit emitted in this audit used 32 gates. The checker also passed 3,000 seeded tests exercising both orientations and three boundary cases. To emit a circuit for an individual table, pass eight hexadecimal row bytes, with column zero in the least-significant bit.

```sh
python3 verify.py ea f9 e7 df bf 7f ea f9
```

The output uses wires 0–7 for row inputs, 8–15 for column inputs and 16 onward for gates in list order. The maximum is an upper bound on the cost of these tables. It does not establish that any particular table needs 32 gates.
