"""Optional exact search within OR-only row dictionaries. Requires python-sat."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
import json
from circuits import Circuit, check, indices, transpose, lean_file


def search(rows, budget, side=0, disjoint=False):
    profiles = rows if side == 0 else transpose(rows)
    targets = sorted(set(profiles) - {0, 255})
    candidates = [m for m in range(1, 255) if any(m & t == m for t in targets)]
    costs = [m for m in candidates if m.bit_count() > 1]
    pool = IDPool()
    selected = {m:pool.id(('set',m)) for m in candidates}
    formula = [[selected[m]] for m in candidates if m.bit_count()==1 or m in targets]
    options = {}
    for m in costs:
        parts = [x for x in candidates if x != m and x & m == x]
        choices = []
        for a,b in combinations(parts,2):
            if a | b != m or (disjoint and a & b):
                continue
            v = pool.id(('pair',m,a,b))
            formula.extend(([-v,selected[a]],[-v,selected[b]]))
            choices.append((v,a,b))
        formula.append([-selected[m], *(v for v,a,b in choices)])
        options[m] = choices
    formula.extend(CardEnc.atmost([selected[m] for m in costs],bound=budget,
                                  vpool=pool,encoding=EncType.seqcounter).clauses)
    with Solver(name='cadical195',bootstrap_with=formula) as solver:
        if not solver.solve():
            return None
        model = {v for v in solver.get_model() if v>0}
    g = Circuit()
    wires = {1<<j: j+8-side for j in range(8)}
    for s in sorted(costs,key=int.bit_count):
        if selected[s] in model:
            _,a,b = next(o for o in options[s] if o[0] in model)
            wires[s] = g.gate('or',wires[a],wires[b])
    terms = []
    for m in dict.fromkeys(profiles):
        if not m:
            continue
        x = g.union(i+side for i,v in enumerate(profiles) if v==m)
        terms.append(x if m==255 else g.gate('and',x,wires[m]))
    c=g.finish(g.union(terms))
    check(rows,c)
    return c


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('budget',type=int,help='number of OR gates for the dictionary alone')
    p.add_argument('rows',nargs=8,help='eight hexadecimal row masks')
    p.add_argument('--transpose',action='store_true')
    p.add_argument('--disjoint',action='store_true')
    p.add_argument('--json',type=Path)
    a=p.parse_args()
    r=[int(m,16) for m in a.rows]
    c=search(r,a.budget,8 if a.transpose else 0,a.disjoint)
    print('UNSAT within the specified dictionary model' if c is None else f"SAT, {len(c['gates'])} gates including selection")
    if c and a.json:
        a.json.write_text(json.dumps(c,indent=2))
