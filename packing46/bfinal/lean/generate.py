"""Find a small covering obstruction in every serialized partial packing."""
from itertools import combinations
from pathlib import Path
import sys


def extract(line):
    t, data = line.split()
    assert len(t) == 42 and len(data) == 147
    assert set(t) <= set('0123') and set(data) <= set('012345')
    blocks = [set(range(6*g,6*g+6)) | {45} for g in range(7)]
    for j in range(3):
        blocks.append({x for x in range(42) if int(t[x]) == j} | ({42,43,44}-{42+j}))
    for r in range(21):
        blocks.append({6*g + int(data[7*r+g]) for g in range(7)})
    assert all(len(b)==7 for b in blocks)
    assert all(len(b & c)<=1 for b,c in combinations(blocks,2))
    for h in range(42):
        U = [i for i,b in enumerate(blocks) if h in b]
        if len(U) != 6:
            continue
        rest = set(range(46)) - set.union(*(blocks[i] for i in U))
        assert len(rest) == 9
        masks = {i:b&rest for i,b in enumerate(blocks) if b&rest}
        def find(left, depth):
            if not left:
                return []
            if depth == 0:
                return None
            x = min(left)
            for i in sorted(masks,key=lambda i:(-len(left&masks[i]),i)):
                if x in masks[i]:
                    out = find(left-masks[i],depth-1)
                    if out is not None:
                        return [i]+out
            return None
        V = find(rest,5)
        if V:
            while len(V)<5:
                V.append(next(i for i in masks if i not in V))
            return h, U, V, blocks, rest
    raise RuntimeError("no small covering obstruction")


def generate(arrays):
    assert __debug__ and len(arrays)==6
    cert = [extract(s) for s in arrays]
    print('''import Cover

/- Generated from the ordered six-array file by generate.py.
   Lines 0 to 6 are pivot lines, 7 to 9 double-tag lines,
   and 10 to 30 plain lines. Point numbers begin at zero. -/
namespace Packing46.CaseB
set_option maxHeartbeats 50000000
set_option maxRecDepth 40000
''')
    def table(name, n, fn):
        print(f'def {name} (q : Fin 6) : Family {n} := fun j => match q.val, j.val with')
        for q,(h,u,v,blocks,rest) in enumerate(cert):
            for j,i in enumerate(fn(u,v)):
                print(f'  | {q}, {j} => '+'{'+', '.join(map(str,sorted(blocks[i])))+'}  -- line '+str(i))
        print('  | _, _ => ∅\n')
    print('def center (q : Fin 6) : P := match q.val with')
    for q,(h,u,v,blocks,rest) in enumerate(cert):
        print(f'  | {q} => {h}')
        print(f'array {q} center {h} through',*u,'cover',*v,'remaining',*sorted(rest),file=sys.stderr)
    print('  | _ => 0\n')
    table('through',6,lambda u,v:u)
    table('extra',5,lambda u,v:v)
    print('''theorem centers : ∀ q : Fin 6, ∀ i, center q ∈ through q i := by decide +kernel
theorem avoids : ∀ q : Fin 6, ∀ j, center q ∉ extra q j := by decide +kernel
theorem covers : ∀ q : Fin 6, ∀ x : P,
    (∃ i, x ∈ through q i) ∨ ∃ j, x ∈ extra q j := by decide +kernel

/-- None of these six prescribed eleven-line subfamilies can occur
inside a linear system of forty-six seven-point lines on forty-six points. -/
theorem no_completion {F : Family 46} (sz : Regular F) (lin : Linear F)
    (q : Fin 6)
    (u : ∀ i, ∃ k, F k = through q i)
    (v : ∀ j, ∃ k, F k = extra q j) : False :=
  forbidden_cover sz lin (centers q) (avoids q) (covers q) u v

end Packing46.CaseB

#print axioms Packing46.CaseB.no_completion''')


if __name__=='__main__':
    generate([s for s in Path(sys.argv[1]).read_text().splitlines() if s.strip()])
