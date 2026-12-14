"""Arithmetic and graph checks for siblings.md. Requires no third-party packages.

External inputs from Yibo Gao, Electron. J. Combin. 25(4), P4.10 (2018),
Theorem 15 and Section 5 Case 2. This program does not repeat that search.
"""
from itertools import product
from math import comb

GAO_MAX = 25
GAO_DEGREES_AT_25_IF_MAX_AT_MOST_FIVE = {0, 4, 5}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def pair_bound(points, blocks, expected):
    d, r = divmod(7 * blocks, points)
    minimum = (points - r) * comb(d, 2) + r * comb(d + 1, 2)
    edges = comb(blocks, 2) - minimum
    check((d, r, minimum, edges) == expected, "Unexpected degree calculation")
    print(f"v={points}, m={blocks}: at least {minimum} intersecting pairs, "
          f"at most {edges} disjoint pairs, independent set >= {blocks - edges}")
    return edges


def main():
    edges = pair_bound(42, 32, (5, 14, 490, 6))
    check(32 - edges > GAO_MAX, "Size contradiction failed")

    edges = pair_bound(41, 29, (4, 39, 402, 4))
    check(29 - edges == GAO_MAX, "Balanced degrees were not forced")
    check(29 - (edges - 1) > GAO_MAX, "Matching was not forced")
    for special in range(3):
        degree = 28 - (7 - special) * 4 - special * 3
        check(degree == special, "Block degree formula failed")

    isolates = 29 - 2 * edges
    # 0 chooses the x-endpoint of a matching edge, 1 the y-endpoint.
    witnesses = []
    for choices in product((0, 1), repeat=edges):
        dx, dy = choices.count(0), choices.count(1)
        check(isolates + dx + dy == GAO_MAX, "Selected size mismatch")
        if (dx, dy) == (1, 3):
            check(dx not in GAO_DEGREES_AT_25_IF_MAX_AT_MOST_FIVE,
                  "Gao's specified profile did not exclude this selection")
            witnesses.append(choices)
    check(len(witnesses) == 4, "One-versus-three selections missing")
    print(f"{len(witnesses)} independent selections force degrees (1, 3).")
    print("Checks passed, conditional on Gao's two stated results.")


if __name__ == "__main__":
    main()
