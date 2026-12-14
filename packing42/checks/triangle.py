"""Order six pure partial planes with three noncollinear full pencils have <=23 lines."""
from itertools import permutations
from collections import Counter

P = list(permutations(range(5)))

def squares(rows=(P[0],)):
    if len(rows) == 5:
        yield rows
    else:
        for row in P:
            if row[0] == len(rows) and all(a != b for r in rows for a,b in zip(r,row)):
                yield from squares(rows + (row,))

def extras(L):
    for missing in range(5):
        for p in P:
            cells = {(i,p[i]) for i in range(5) if i != missing}
            skipped = set(range(5)) - {L[i][j] for i,j in cells}
            if len(skipped) == 1:
                yield cells | {(5,missing),(6,p[missing]),(7,skipped.pop())}

def largest(lines):
    best = 0
    while len(lines) > best:
        x = lines.pop()
        compatible = [y for y in lines if len(x & y) == 1]
        best = max(best, 1 + largest(compatible))
    return best

def stats(L):
    lines = list(extras(L))
    return len(lines), largest(lines)

if __name__ == "__main__":
    print(Counter(stats(L) for L in squares()))
