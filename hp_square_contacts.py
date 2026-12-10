"""A short optimality certificate for OpenGoat's square-lattice HP examples.

Run with Python 3.10 or later: python3 hp_square_contacts.py
No external dependencies. The census covers all H/P sequences of lengths 1 to 8.

OpenGoat threads:
  HP-DEFS   https://opengoat.com/pnp/lemmas/og-6bc88be5aad1
  HP-PARITY https://opengoat.com/pnp/lemmas/og-ac5ef994ee95
  HP-SMALL  https://opengoat.com/pnp/lemmas/og-ec224d7a0586
Credit: lizthegrey and 0xshuzo supplied parity bounds. devtrf, 0xshuzo
and lizthegrey reported the exhaustive optima. The example walks below are
from HP-SMALL. All comparisons below use its unordered nonconsecutive H pairs.

Grid bound. A self-avoiding n-site chain visits r rows and c columns.
Horizontal adjacencies number at most n-r, and vertical ones at most n-c.
The chain uses n-1 of these edges. Hence contacts <= n+1-r-c. Since
r*c >= n, contacts <= n+1-ceil(2*sqrt(n)). For n=4,6,8 the ceilings on
contact counts are 1,2,3. The four published walks attain their respective
ceilings. The underlying perimeter inequality is classical (Harary and
Harborth, Extremal animals, 1976; also Sascha Kurz, Counting polyominoes
with minimum perimeter, https://epub.uni-bayreuth.de/id/eprint/872/).

Parity. Colour the square grid like a chessboard. Every contact joins
opposite index parities. Consecutive residues cannot contribute. Moreover
each interior H has at most two free neighbours, each endpoint H at most
three. Sum these capacities separately on either parity.

Local exclusion. Suppose both (i,j) and (i+1,j+1) are contacts, and j-i is
3 or 5. These two contacts and two chain edges would form a simple grid
four-cycle, which is a unit square. Sites i+1 and j occupy opposite corners.
The intervening chain must connect those corners while avoiding the other
two (occupied by i and j+1). Rotate and translate the opposite corners to
(0,0),(1,1). The only permitted first neighbours are (-1,0),(0,-1) and the
only permitted penultimate neighbours are (2,1),(1,2). Each first-to-
penultimate distance is 4, so the detour takes at least 6 steps. The chain
has just j-i-1, either 2 or 4. Thus the two contacts cannot coexist.
For each such gap, a run of r eligible starts yields at most ceil(r/2)
contacts. Subtract floor(r/2) from its candidate count; the two gap
classes consist of distinct pairs. These bounds apply for all lengths.
Equality for a particular sequence requires a realizable fold.
"""

from itertools import combinations, product
from math import isqrt

MOVES = {"E": (1, 0), "N": (0, 1), "W": (-1, 0), "S": (0, -1)}
EXAMPLES = {"HHHH": "ENW", "HPPH": "ENW", "HHPPHH": "EENWW",
            "HPHPHHPH": "ENENWWS"}


def grid_bound(n):
    return n + 1 - (isqrt(4 * n - 1) + 1) if n else 0


def candidate_pairs(word):
    return [(i, j) for i, j in combinations(range(len(word)), 2)
            if j - i > 1 and (j - i) % 2 == 1 and word[i] == word[j] == "H"]


def contact_bound(word, *, exclude_squares):
    if len(word) <= 1:
        return 0
    capacities = [0, 0]
    for i, char in enumerate(word):
        if char == "H":
            capacities[i % 2] += 3 if i in (0, len(word) - 1) else 2
    pairs = set(candidate_pairs(word))
    count = len(pairs)
    if exclude_squares:
        for gap in (3, 5):
            run = 0
            for i in range(len(word) - gap):
                if (i, i + gap) in pairs:
                    run += 1
                    if run % 2 == 0:
                        count -= 1
                else:
                    run = 0
    return min(grid_bound(len(word)), *capacities, count)


def contact_set(points):
    return frozenset((i, j) for i, j in combinations(range(len(points)), 2)
                     if j - i > 1 and abs(points[i][0] - points[j][0])
                     + abs(points[i][1] - points[j][1]) == 1)


def witness(word, moves):
    points = [(0, 0)]
    for direction in moves:
        dx, dy = MOVES[direction]
        x, y = points[-1]
        points.append((x + dx, y + dy))
    assert len(points) == len(set(points)) == len(word)
    return sorted(p for p in contact_set(points) if all(word[i] == "H" for i in p))


def maps_for_length(n):
    # Enumerate every self-avoiding walk starting at (0,0), keeping distinct contact maps.
    maps = set()
    points = [(0, 0)]
    occupied = set(points)

    def extend():
        if len(points) == n:
            maps.add(contact_set(points))
            return
        x, y = points[-1]
        for dx, dy in MOVES.values():
            site = (x + dx, y + dy)
            if site not in occupied:
                points.append(site)
                occupied.add(site)
                extend()
                occupied.remove(site)
                points.pop()

    extend()
    return maps


if __name__ == "__main__":
    for word, moves in EXAMPLES.items():
        pairs = witness(word, moves)
        assert len(pairs) == grid_bound(len(word))
        print(f"{word:8}  {moves:8}  {len(pairs)} contacts, witness {pairs}")
    print("Length  Words  Exact before local rule  Exact with local rule")
    for n in range(1, 9):
        maps = maps_for_length(n)
        for contact_map in maps:
            for i, j in contact_map:
                if j - i in (3, 5):
                    assert (i + 1, j + 1) not in contact_map
        baseline = improved = 0
        for labels in product("HP", repeat=n):
            word = "".join(labels)
            eligible = set(candidate_pairs(word))
            optimum = max(len(eligible & contact_map) for contact_map in maps)
            old = contact_bound(word, exclude_squares=False)
            new = contact_bound(word, exclude_squares=True)
            assert optimum <= new <= old
            baseline += old == optimum
            improved += new == optimum
        print(f"{n:6}  {2 ** n:5}  {baseline:23}  {improved:21}")
        assert improved == (2 ** n if n <= 7 else 216)
