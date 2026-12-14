"""Count possible singleton lines through each active anchor independently."""
from collections import Counter
from itertools import combinations, product
import sys


def read(line):
    t, r = line.split()
    assert len(t) == 42 and set(t) <= set('0123')
    assert len(r) == 147 and set(r) <= set('012345')
    assert all(t.count(i) == 5 for i in '012')
    for i in '012':
        assert len({x // 6 for x in range(42) if t[x] == i}) == 5
    rows = [{6*j+int(r[7*a+j]) for j in range(7)} for a in range(21)]
    for row in rows:
        assert all(sum(t[x] == i for x in row) <= 1 for i in '012')
    assert all(len(a & b) <= 1 for a, b in combinations(rows, 2))
    support = [{a for a in range(21) if x in rows[a]} for x in range(42)]
    for x, sx in enumerate(support):
        assert len(sx) in (range(3,7) if t[x] == '3' else (4,5))
    return t, support


def count_sets(t, support, h):
    eligible = [[support[x] for x in range(6*g,6*g+6)
                 if t[x] == '3' and support[x].isdisjoint(support[h])]
                for g in range(7) if g != h//6]
    assert len(eligible) == 6 and all(len(g)<=2 for g in eligible)
    return sum(all(a.isdisjoint(b) for a,b in combinations(candidate,2))
               for gs in combinations(eligible,5) for candidate in product(*gs))


def check(line):
    t, support = read(line)
    opts = [count_sets(t,support,h) for h in range(42)
            if t[h] != '3' and len(support[h]) == 4]
    assert 12 <= len(opts) <= 15
    return opts


def main():
    assert __debug__
    lines = Counter()
    failures = Counter()
    for line in sys.stdin:
        if not line.strip():
            continue
        opts = check(line)
        lines.update(opts)
        failures[opts.count(0)] += 1
    assert lines
    print('instances', sum(failures.values()))
    print('active anchors', sum(lines.values()))
    print('candidate counts by anchor', sorted(lines.items()))
    print('impossible anchor counts by instance', sorted(failures.items()))
    if failures[0]:
        raise SystemExit('Some inputs require a stronger test.')


if __name__ == '__main__':
    main()
