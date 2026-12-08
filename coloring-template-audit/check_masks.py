"""Replay the two public 3-variable rule lists independently of Lean.
Usage: python3 check_masks.py /path/to/upstream/lean/PEqualNP/Outside
"""
import itertools
import sys
from pathlib import Path
from find_obstruction import find_image

def rules_from(path, name, size):
    text = path.read_text().split("def " + name + " :", 1)[1].split(":=", 1)[1]
    rules = []
    for raw in text.split("[", 1)[1].split("]", 1)[0].split(","):
        op, *args = raw.strip().split()
        rules.append((op.split(".")[-1], *map(int, args)))
    assert len(rules) == size
    return rules

def graph_mask(edges):
    return sum(1 << (v * (v - 1) // 2 + u) for u, v in edges)

def run_template(n, edges, rules):
    tuples = [(x, y, z) for z in range(n) for y in range(n) for x in range(n)]
    all_bits = (1 << len(tuples)) - 1
    atoms = {}
    fibers = {}
    for r in rules:
        op, a, *args = r
        if op in {"eq","lt","E"} and r not in atoms:
            b = args[0]
            def match(t):
                x, y = t[a-1], t[b-1]
                if op == "eq": return x == y
                if op == "lt": return x < y
                return tuple(sorted((x, y))) in edges
            atoms[r] = sum(1 << i for i, t in enumerate(tuples) if match(t))
        if op == "ex" and a not in fibers:
            groups = {}
            for i, t in enumerate(tuples):
                key = t[:a-1] + t[a:]
                groups[key] = groups.get(key, 0) | (1 << i)
            fibers[a] = tuple(groups.values())
    state = (0,) * len(rules)
    seen = {}
    clock = len(rules) * len(tuples)
    i = 0
    while i < clock:
        if state in seen:
            period = i - seen[state]
            i += ((clock - i) // period) * period
            if i == clock: break
        else:
            seen[state] = i
        cur = []
        for r in rules:
            op, a, *tail = r
            if r in atoms: val = atoms[r]
            elif op == "prev": val = state[a-1]
            elif op == "not": val = all_bits ^ cur[a-1]
            elif op == "and": val = cur[a-1] & cur[tail[0]-1]
            elif op == "or": val = cur[a-1] | cur[tail[0]-1]
            elif op == "ex": val = sum(g for g in fibers[a] if g & cur[tail[0]-1])
            else: raise ValueError(op)
            cur.append(val)
        state = tuple(cur)
        i += 1
    return state[-1] == all_bits

def main():
    base = Path(sys.argv[1])
    programs = [rules_from(base / "L_lib_7447.lean", "T", 57),
                rules_from(base / "L_lib_7483.lean", "template", 54)]
    edges = {tuple(sorted(e)) for i in range(5)
             for e in [(i,(i+1)%5),(i,5+(i+1)%5),(i,5+(i-1)%5),(i+5,10)]}
    positive = (edges - {(0,1),(2,6)}) | {(0,2),(1,6)}
    for es, expected_count, mask in [(edges, 0, 34903520977275493),
                               (positive, 108, 34903520977209958)]:
        assert graph_mask(es) == mask
        assert len(es) == 20
        assert [sum(x in e for e in es) for x in range(11)] == [4]*5 + [3]*5 + [5]
        assert not any({(a,b),(a,c),(b,c)} <= es for a,b,c in itertools.combinations(range(11),3))
        count = sum(all(c[x] != c[y] for x,y in es) for c in itertools.product(range(3),repeat=11))
        values = [run_template(11,es,r) for r in programs]
        assert count == expected_count and values == [True,True]
        image = find_image(11, mask)
        assert (image is not None) == (expected_count == 0)
        if image is not None:
            assert all(tuple(sorted((image[u], image[v]))) in es for u, v in edges)
        print(f"mask {mask}: 57-rule={values[0]}, 54-rule={values[1]}, proper labeled three-colorings={count}")
    # A larger odd-cycle base separates the fixed obstruction from the family repair.
    cycle = 7
    larger = {tuple(sorted(edge)) for i in range(cycle) for edge in
              [(i, (i+1) % cycle), (i, cycle+(i+1) % cycle),
               (i, cycle+(i-1) % cycle), (cycle+i, 2*cycle)]}
    m = graph_mask(larger)
    assert m == 40247916536788695278054951404069
    assert find_image(15, m) is None
    assert not any({(a,b), (a,c), (b,c)} <= larger for a,b,c in itertools.combinations(range(15),3))
    print(f"mask {m}: no Grötzsch map; Mycielski base is a seven-cycle")

if __name__ == "__main__":
    main()
