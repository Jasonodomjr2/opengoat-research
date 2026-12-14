"""Derive certified subfamily exclusions from 81 ordered Case A arrays."""
from itertools import combinations
from pathlib import Path
from clique import blocks, cover
import json
import sys

def cert(line,choice):
    lines=blocks(line)
    assert len(lines)==28 and all(len(l)==7 for l in lines)
    a,b,v=cover(lines) if choice is None else choice
    u=[i for i,l in enumerate(lines) if a in l]
    assert len(u)==5 and len(v)==5 and a!=b and 0<=a<46 and 0<=b<46
    free=set(range(46)).difference(*(lines[i] for i in u))
    assert len(free)==15 and free-{b}<=set.union(set(),*v)<=free
    needed=set()
    for c in v:
        for x,y in combinations(c,2):
            [j]=[j for j,l in enumerate(lines) if x in l and y in l]
            assert a not in lines[j]
            needed.add(j)
    w=sorted(needed)
    assert set.union({b},*(lines[i] for i in u),*v)==set(range(46))
    return a,b,lines,u,v,w

def fs(x):
    return '{'+','.join(map(str,sorted(x)))+'}' if x else '∅'

def generate(data,choices):
    assert len(choices)==81
    assert __debug__ and len(data)==81 and len(set(data))==81
    print('''import CliqueCover

/- Generated with generate.py from the 81 ordered Case A arrays. -/
namespace Packing46.CaseA.Cover
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def five (s t u v w : Finset P) : Family 5 := fun i => match i.val with
  | 0 => s
  | 1 => t
  | 2 => u
  | 3 => v
  | _ => w
''')
    names=[]
    for q,line in enumerate(data):
        a,b,lines,u,v,w=cert(line,choices[q])
        print(q,'center',a,'avoid',b,'through',*u,'witnesses',*w,file=sys.stderr)
        name='case'+str(q)
        names.append(name)
        print(f'def {name} : Cert := ⟨{a}, {b},')
        print('  five '+' '.join(fs(lines[i]) for i in u)+',')
        print('  five '+' '.join(fs(c) for c in v)+',')
        print('  ['+', '.join(fs(lines[i]) for i in w)+']⟩\n')
    print('def data : List Cert := [')
    print(',\n'.join('  '+', '.join(names[j:j+9]) for j in range(0,len(names),9))+']\n')
    print('''theorem count : data.length = 81 := by decide +kernel
theorem checked : ∀ d ∈ data, Good d := by decide +kernel

/-- Every one of the 81 listed certificates is incompatible with a
linear family of 46 seven-point lines on the 46 points. -/
theorem no_completion {F : Family 46} (sz : Regular F) (lin : Linear F)
    {d : Cert} (hd : d ∈ data) (hp : Present F d) : False :=
  forbidden sz lin (checked d hd) hp

end Packing46.CaseA.Cover
#print axioms Packing46.CaseA.Cover.count
#print axioms Packing46.CaseA.Cover.no_completion''')

if __name__=='__main__':
    choices=([None]*81 if sys.argv[2:]==['--search'] else
             json.loads(Path(__file__).with_name('choices.json').read_text()))
    generate([line for line in Path(sys.argv[1]).read_text().splitlines() if line.strip()],choices)
