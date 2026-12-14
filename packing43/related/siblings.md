# Two adjacent bounds for seven-subset packings

**Jasonodomjr2 · Research note · 13 December 2026**

| Quantity | Interval in Brouwer [1] | Interval using this note |
|---|---:|---:|
| A(41, 12, 7) | 26–29 | 26–28 |
| A(42, 12, 7) | 30–34 | 30–31 |

The lower endpoints come from [1]. These deductions depend on Gao [2], independently of the 43-point upper-bound proof. No claim of priority is made.

## Common reduction

A binary word of weight seven corresponds to a seven-element set. Distance at least 12 means that any two distinct sets share at most one point. In a family of m such sets on v points let d(x) count sets through x. Join two sets by an edge when they are disjoint. The edge count is

    e = C(m,2) − ∑ₓ C(d(x),2),     ∑ₓ d(x) = 7m.

A pair of intersecting sets contributes exactly once to the sum. The sum is minimized at the unique degree multiset whose entries differ by at most one. Indeed, transferring one unit from a to b with a ≥ b + 2 decreases the sum by a − b − 1. This minimizes over integer lists and requires no existence assumption for a balanced packing.

Removing an endpoint of each edge leaves at least m − e mutually intersecting sets. After adding unused points to reach 43 points, these form a pure partial plane of order six. We use the following two precise consequences of Gao’s computational classification [2].

1. Any such plane has at most 25 lines.
2. A plane with 25 lines and maximum point degree at most five has 15 points of degree five, 25 of degree four and three unused points. In particular it has no point of degree one. See Theorem 15, the proof in §5 Case 2, and the models in Appendix 6.1. A 25-line plane is automatically saturated by the first statement.

## Forty-two points

If 32 sets exist, the 224 incidences balance as 14 degrees of six and 28 degrees of five. At least 14·15 + 28·10 = 490 pairs intersect. Of the 496 pairs, at most six are disjoint. Deleting at most six sets therefore leaves at least 26 mutually intersecting sets, contradicting the first consequence. Any larger family would contain a 32-set subfamily.

## Forty-one points

Suppose there are 29 sets. Their 203 incidences balance as 39 degrees of five and two degrees of four. At least 39·10 + 2·6 = 402 of the 406 pairs intersect. Hence e ≤ 4, while the first consequence forces e ≥ 4. The point degrees attain the balanced minimum. Name the two degree-four points x and y.

The four edges form a matching. If two shared an endpoint, deleting that endpoint and one endpoint from each remaining edge would leave at least 26 mutually intersecting sets. Furthermore the graph degree of a set B is

    28 − ∑_{z ∈ B} (d(z) − 1) = |B ∩ {x,y}|.

Thus the 21 isolated sets contain neither x nor y. Every endpoint contains exactly one of the two points. Since disjoint sets cannot share a point, each matching edge has one endpoint through x and the other through y.

Keep all 21 isolated sets, choose the x-endpoint on one edge and the y-endpoints on the other three. These 25 sets meet pairwise, have maximum point degree at most five, and contain x exactly once. This contradicts the second consequence. A larger family would contain 29 sets, completing the argument.

## Scope of the check

Run `python3 check_siblings.py` with a standard Python installation. It checks the counts, the degree formula, and the independent selections for the matching. It takes Gao’s two consequences as inputs. It does not rerun Gao’s searches or certify that the bounds are best possible.

## References

[1] A. E. Brouwer, [Bounds for constant weight codes](https://aeb.win.tue.nl/codes/Andw.html), table “Values of A(n,12,7)” for n = 41 and n = 42, consulted 13 December 2026.

[2] Yibo Gao, [The Largest Pure Partial Planes of Order 6 Have Size 25](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v25i4p10/pdf), Electronic Journal of Combinatorics 25(4) (2018), P4.10. See Definition 2, §§4.5–4.6, Theorem 15, §5 Case 2 and Appendix 6.1.
