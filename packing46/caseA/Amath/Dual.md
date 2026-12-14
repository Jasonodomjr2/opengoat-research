# A second way to exclude the surviving cores

This check starts with the per-core counts from the search of the three remaining columns. It uses the reported zero triple counts. For every core with a positive triple count, it recomputes its columns, compatible pairs and triples and verifies all three counts. It then tests a different necessary condition for completion.

## Why the transpose matters

For each tag, its six lines besides $L$ partition the 20 low points by incidence. Their low-point sets consist of two quadruples and four triples, with a different $H$ group missing from each triple. No two low points on the same tagged line can occur together on a plain row. Nor can two such points occur together on two tagged lines.

Thus the three tags give exactly the same *kind* of three-column problem on the transposed central array. A full configuration must admit a triple of columns on each side. Keep the original labels on the transpose, so the columns of the first problem describe $V$ points by their plain rows and those of the second describe tagged lines by their low points. This argument does not assume self-duality.

## The obstruction

Each $V$ point $v$ appearing on three plain rows needs three tagged lines. Its three rows involve nine distinct low points. A tagged line using even one of those nine cannot contain $v$, because it would repeat a pair.

For a given pair of triples, count the eligible tagged lines for each of the twelve such $V$ points, then take the smallest count. A completion requires a minimum of at least three. This test even allows all eligible lines to be counted regardless of which tag they use.

Of the 63 cores with a triple, ten have triples on both sides. Those ten have 26 original triples. Pairing each with every triple for its transpose produces 180 choices.

| Fewest eligible lines for a point of plain degree three | Paired choices |
| ---: | ---: |
| 0 | 72 |
| 1 | 65 |
| 2 | 43 |
| 3 or more | 0 |

Thus every choice fails before placing any $V$ point on a tagged line.

## Reproduction

Run the following with Python 3.10 or later, passing the generated per-core table. The first field is the 25-digit core code and the last three are the column, pair and triple counts. The script accepts either version of that table, with or without the extra four-clique count.

    python3 bridge.py < counts.txt

The script uses ordinary Cartesian products to list valid classes, then forms partitions by choosing two disjoint quadruples and three disjoint triples. The complement must be the fourth triple. It lists compatible triples of partitions by intersecting lists of earlier neighbors. Relabeling points within a column and permuting entire columns changes none of the eligibility counts.
