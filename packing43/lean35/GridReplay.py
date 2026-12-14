"""Independent finite search for GridSeed with a distinguished class of size 5 or 6.

Run with Python 3.10+ from any directory. This checks the mathematical
conditions directly, using only the seven representative lists and the
row catalogue. No precomputed search plans or masks are used.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE if (HERE / "MixedRows.lean").exists() else HERE.parent
TAG = [''.join(map(str, (a,b,c))) for a in range(6)
       for b in range(2) for c in range(2) if a+b+c in (5,6)]
ALL = (1 << 2160) - 1


def chart(t, w):
    coords = {(i, w[i]) for i in range(1,6)}
    if t == 2:
        return frozenset({6*j+i for i,j in coords} | {36})
    body = {6*i+j for i,j in coords}
    if t == 1:
        return frozenset(body | {37})
    return frozenset(body | ({w[0]} if w[0] else {36,37}))


def row_data():
    words = []
    pattern = r'def r(\d+) : TRow := \(([012]), word6 ([0-5 ]+)\)'
    for index, t, w in re.findall(pattern, (ROOT / 'MixedRows.lean').read_text()):
        assert len(words) == int(index)
        words.append((int(t), tuple(map(int, w.split()))))
    expected = {(0,w) for w in permutations(range(6))}
    expected |= {(t,(0,)+w) for t in [1,2] for w in permutations(range(6),5)}
    assert set(words) == expected and len(words) == 2160
    charts = [chart(*row) for row in words]
    assert len(set(charts)) == 2160
    return words, charts


def stages(tag):
    text = (ROOT / f'MixedStage{tag}.lean').read_text()
    data = []
    for index, row in re.findall(r'def m'+tag+r'_(\d+) : List TRow := \[([r\d, ]+)\]', text):
        assert int(index) == len(data)
        data.append(tuple(int(x) for x in re.findall(r'r(\d+)', row)))
    assert data
    return data


def const_mask(items):
    return sum(1 << i for i in items)


WORDS, CHARTS = row_data()
INDEX = {v:i for i,v in enumerate(CHARTS)}
BITS = [const_mask(x) for x in CHARTS]
DISJ = [const_mask(j for j,y in enumerate(BITS) if not x & y) for x in BITS]
ADJ = [const_mask(j for j,y in enumerate(BITS) if (x & y).bit_count() <= 1) for x in BITS]
GROUP = [const_mask(i for i,(u,w) in enumerate(WORDS) if u == t and (u or w[0]))
         for t in range(3)]
ANCHOR = INDEX[chart(0,(1,0,2,3,4,5))]


@cache
def fixers(i):
    # All coordinate relabelings fixing both zero axes and sending i to ANCHOR.
    t, p = WORDS[i]
    assert t == 0 and p[0] != 0
    maps = []
    target = WORDS[ANCHOR][1]
    for tail in permutations(range(1,6)):
        first = (0,) + tail
        second = [None]*6
        for j in range(6):
            second[p[j]] = target[first[j]]
        if second[0] == 0:
            cells = tuple(6*a+b for a in first for b in second) + (36,37)
            assert frozenset(cells[x] for x in CHARTS[i]) == CHARTS[ANCHOR]
            maps.append(cells)
    assert len(maps) == 24
    return maps


@cache
def images(i, j):
    return tuple(INDEX[frozenset(mapping[c] for c in CHARTS[j])]
                 for mapping in fixers(i))


def orbit_count(families, tag):
    # Within an orbit, anchored families form a complete invariant. Their
    # number times 600 divided by the number of type-0 charts gives the
    # number of families in that orbit, by counting incidences with anchors.
    seen, total = set(), 0
    a,b,c = map(int, tag)
    for D in families:
        assert len(D) == a+b+c
        assert all(BITS[i].bit_count()==6 for i in D)
        assert all(not BITS[i] & BITS[j] for i,j in combinations(D,2))
        assert [sum(WORDS[i][0] == t for i in D) for t in range(3)] == [a,b,c]
        orbit = set()
        for i in D:
            if WORDS[i][0] == 0:
                orbit.update(tuple(sorted(row)) for row in zip(*(images(i,j) for j in D)))
        canonical = min(orbit)
        assert canonical not in seen and ANCHOR in canonical
        seen.add(canonical)
        total += len(orbit)
    return total


def rooted_count(tag):
    # Count all disjoint families containing ANCHOR. For each type we
    # require increasing row numbers to count each family exactly once.
    a,b,c = map(int,tag)
    def dfs(mask, kinds):
        avail = mask & GROUP[kinds[0]]
        if len(kinds) == 1:
            return avail.bit_count()
        num = 0
        while avail:
            bit = avail & -avail
            avail -= bit
            mask ^= bit
            num += dfs(mask & DISJ[bit.bit_length()-1], kinds[1:])
        return num
    return dfs(DISJ[ANCHOR], [0]*(a-1) + [1]*b + [2]*c)


def paintable(ids, limit):
    # Symmetry between unused colors allows trying just one unused color.
    todo = [BITS[i] for i in ids if len(CHARTS[i]) == 6]
    todo_copy = todo.copy()
    todo.sort(key=lambda x: sum(bool(x&y) for y in todo_copy), reverse=True)
    colors = [0]*limit
    def solve(k):
        if k == len(todo):
            return True
        x = todo[k]
        for j,c in enumerate(colors):
            if not c & x:
                colors[j] |= x
                if solve(k+1):
                    return True
                colors[j] = c
                if not c:
                    break
        return False
    return solve(0)


def search(D, stats, target=18, limit=3, cut=3):
    # The k-th bucket contains all rows with exactly k misses against D.
    buckets = [ALL]+[0]*cut
    for i in D:
        hit = ADJ[i] & ~DISJ[i]
        missed = DISJ[i]
        for k in reversed(range(cut+1)):
            buckets[k] = buckets[k] & hit
            if k:
                buckets[k] |= buckets[k-1] & missed
    selected = []
    def visit(pool, n, budget):
        stats['nodes'] += 1
        if n == 0:
            stats['leaves'] += 1
            if paintable(selected, limit):
                return tuple(selected)
            return
        # A partial pool must be able to fill all n slots under the
        # budget even if every available pair were compatible.
        while True:
            # Charge one unit per unfilled slot when advancing
            # from cost j to cost j+1.
            need, left = n, budget
            bit = 0
            for j in range(budget+1):
                choices = pool & buckets[j]
                if not bit and choices:
                    bit = choices & -choices
                    k = j
                need -= choices.bit_count()
                if need <= 0:
                    break
                left -= need
                if left < 0:
                    return
            else:
                return
            pool ^= bit
            i = bit.bit_length()-1
            selected.append(i)
            ans = visit(pool & ADJ[i], n-1, budget-k)
            selected.pop()
            if ans is not None:
                return ans
    return visit(sum(buckets), target-len(D), cut)


def controls():
    # Positive controls for two relaxations, both with the same D.
    # Indices are from MixedRows.lean. Row 11 is exceptional.
    D = (120,267,424,599,703,2101)
    groups17 = [(151,484,2147), (212,528,647), (344,382,675,817)]
    groups18 = [(151,382,647), (212,300,2147), (344,528), (447,484,675)]
    for target,groups,cut in [(17,groups17,1), (18,groups18,0)]:
        active = sum(groups, ())
        T = (11,) + active
        assert len(CHARTS[11]) == 7 and len(set(D+T)) == target
        assert all(len(CHARTS[i]) == 6 for i in D+active)
        assert all(len(CHARTS[i]&CHARTS[j]) <= 1 for i,j in combinations(D+T,2))
        assert sum(not CHARTS[i]&CHARTS[j] for i in D for j in T) == cut
        for group in [D]+groups:
            assert all(not CHARTS[i]&CHARTS[j] for i,j in combinations(group,2))
        assert paintable(T,len(groups))
        assert not paintable(T,len(groups)-1)
        assert search(D,Counter(),target,len(groups),cut) is not None
        print(f'Control accepted with {target} charts, {len(groups)} colors, cut {cut}.')
    # In the 18-chart control, the intersection graph has no K4,
    # but the neighbors of chart 151 contain an odd cycle.
    assert all(any(not CHARTS[i]&CHARTS[j] for i,j in combinations(Q,2))
               for Q in combinations(active,4))
    cycle = (212,344,300,528,447)
    assert set(cycle) | {151} <= set(active)
    assert all(CHARTS[151]&CHARTS[i] and CHARTS[i]&CHARTS[j]
               for i,j in zip(cycle,cycle[1:]+cycle[:1]))
    print('The 18-chart control contains a five-cycle with a universal neighbor and no K4.')


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    controls()
    grand = Counter()
    print('type  representatives  anchored    total families   DFS calls   color checks')
    for tag in TAG:
        families = stages(tag)
        roots = rooted_count(tag)
        covered = orbit_count(families,tag)
        assert roots == covered, (tag,roots,covered)
        a = int(tag[0])
        assert (roots*600) % a == 0
        stats = Counter(reps=len(families), roots=roots, total=roots*600//a)
        for D in families:
            ans = search(D, stats)
            if ans is not None:
                raise RuntimeError(f"Completion found: {D}, {ans}")
        grand.update(stats)
        print(f'{tag:5} {len(families):12} {roots:10} {stats["total"]:17} '
              f'{stats["nodes"]:11} {stats["leaves"]:14}', flush=True)
    print(dict(grand))
    print('No completion satisfies the grid conditions.')


if __name__ == '__main__':
    main()
