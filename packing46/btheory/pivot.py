"""Direct determinant cross-check on all labeled lifts, including disconnected ones."""
from itertools import combinations, product
from math import isqrt


def determinant(a, scalar):
    # Fraction-free elimination. All tested scalar shifts are positive definite.
    n = len(a)
    m = [[scalar * (i == j) - x for j, x in enumerate(row)] for i, row in enumerate(a)]
    previous = 1
    for k in range(n - 1):
        p = m[k][k]
        assert p > 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = m[i][j] * p - m[i][k] * m[k][j]
                m[i][j], rem = divmod(num, previous)
                assert rem == 0
        previous = p
    return m[-1][-1]


def matrix(n, edges):
    a = [[0]*n for _ in range(n)]
    for i, j in edges:
        assert i != j
        a[i][j] += 1
        a[j][i] += 1
    assert all(sum(row) == 3 for row in a)
    return a


def expand(a, start):
    n = len(a)
    next_id = [start + 3*i for i in range(n)]
    edges = [e for i in next_id for e in combinations(range(i, i+3), 2)]
    for i, j in combinations(range(n), 2):
        for _ in range(a[i][j]):
            edges.append((next_id[i], next_id[j]))
            next_id[i] += 1
            next_id[j] += 1
    assert next_id == [start + 3*(i+1) for i in range(n)]
    return edges


def main():
    edges = list(combinations(range(4), 2))
    sixes = [
        list(product(range(3), range(3, 6))),
        [(i, (i+1) % 3) for i in range(3)] +
        [(i+3, (i+1) % 3 + 3) for i in range(3)] +
        [(i, i+3) for i in range(3)],
        [(4, 5)]*3 + edges,
        [(0, 1), (2, 3), (4, 5)]*3,
    ]
    expected6 = [24*30*27**4, 24*26*27**2*29**2, 24*30*24*28**3, (24*30)**3]
    sf6 = [10, 78, 105, 10]
    signed = {24*28**3: 42, 30*26**3: 195, 724*728: 2*7*13*181}
    seen = set()
    count = 0
    for bits in product((0, 1), repeat=6):
        h8 = matrix(8, [(2*i+b, 2*j+(b ^ flag)) for (i,j),flag in zip(edges,bits) for b in (0,1)])
        s = [[0]*4 for _ in range(4)]
        for (i,j),flag in zip(edges,bits):
            s[i][j] = s[j][i] = 1-2*flag
        d = determinant(s, 27)
        seen.add(d)
        assert isqrt(d * signed[d])**2 == d * signed[d]
        d8 = determinant(h8, 27)
        assert d8 == 24*28**3*d
        for pattern, expected, sf in zip(sixes, expected6, sf6):
            h6 = matrix(6, pattern)
            d6 = determinant(h6, 27)
            assert d6 == expected and isqrt(2*d6*sf)**2 == 2*d6*sf
            a = matrix(46, edges + expand(h8, 4) + expand(h6, 28))
            full = determinant(a, 6)
            assert full == 3*7**3*48**7*d8*d6
            value = 49*full//3
            assert isqrt(value)**2 != value
            count += 1
    assert seen == set(signed)
    print('Signed K4 determinant values', sorted(seen))
    print('All four H6 determinants match.')
    print('Expanded cases checked', count)
    print('Square Gram determinants', 0)


if __name__ == '__main__':
    assert __debug__
    main()
