# What the conditional result means

The checked result is a reduction and a conditional correctness theorem. It does not assume the full projection theorem: it assumes only that projection exists for the single explicit width-six, 59-rule list `fixedTemplate`.

For an original graph with n vertices, the reduction produces 3n+1 vertices: anchor 0 and slots 1+3u+c (c=0,1,2). The witness is precisely a subset of those vertices, encoded by edges to the new last vertex 3n+1. The transformed graph is therefore read at size 3n+2 by the verifier. The witness's anchor bit may be either value; the template excludes both endpoints from the slot tests.

## Formalized

- Exact task definitions, including graph pair-index masks, tuple digits, variable replacement, complement masks, the rule clock, and universal final-relation acceptance.
- Computable graph-mask and witness construction, valid mask bounds, and the exact appended-edge sum in task 31fe8bfec27b.
- Both directions for arbitrary n, including n=0, against the house Boolean `threeCol`.
- The single-projection implication to a correct decision function `answer (3*n+1) r' (encode n m) T'`.
- Linear vertex growth and a quadratic bound on output graph-mask bit width.

## Complexity argument, not formalized as a machine-runtime theorem

Use an explicit graph representation, such as n together with its full adjacency matrix. Complexity is measured in the vertex count or explicit input length, not solely in the binary length of a compact pair (n,m) that might encode many isolated vertices in very few bits.

The implemented `graphMask` construction scans O(n²) pair positions and, for each position, at most O(n²) candidate vertex pairs. Its O(n⁴) predicate tests and operations on O(n²)-bit masks are polynomial. This deliberately simple implementation is not optimized.

For any fixed projected template, width r' and rule count d are constants independent of the input. There are d*N^r' rounds and d rule evaluations per round. Relations have N^r' bits. Atomic rules scan N^r' tuples; existential rules scan at most N further values per tuple. All arithmetic and bit operations act on polynomially many bits, and hence admit polynomial-time implementations. The extra list traversal and relation construction costs also remain polynomial. Consequently, evaluating the fixed projected template after the graph transformation gives a polynomial-time three-coloring algorithm under the ordinary bit-cost model.

This argument does not assert that the literal interpreter is practical, nor that arbitrary-sized natural-number operations have unit cost. A formal cost semantics and its connection to a machine model remain to be supplied. No formal NP-completeness theorem for three-coloring or formal P=NP conclusion is imported or claimed. Combining the checked reduction with those standard external complexity facts identifies the single projection instance as a P-versus-NP-scale bottleneck.

Only the upper bound that each fixed template can be evaluated in polynomial time is needed. There is no need to prove that ordered templates capture every polynomial-time computation, to construct a general projection compiler, or to apply projection a second time. The existentially supplied projected template has fixed width and fixed rule count, which is enough for the usual existence-of-an-algorithm conclusion.

This is a conditional obstruction, not a proof that projection is false and not a proof of P=NP.
