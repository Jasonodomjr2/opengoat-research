"""Generate representatives and one-step symmetry certificates, checked in Lean."""
import itertools
from collections import defaultdict
from functools import lru_cache
W=[bytes(map(int,s.strip())) for s in open("words.csv")]
I={w:k for k,w in enumerate(W)}
fixed={False:[], True:[]}
for s in open('seeds.csv'):
    x=tuple(map(int,s.split()))
    fixed[len(x)==5].append(x)
def word(k):return '(word6 '+' '.join(map(str,W[k]))+')'
def lw(ds):return '['+', '.join(word(d) for d in ds)+']'
def sname(spare,k,n):
    if k==4+spare:return 'seed'+str(6-int(spare))+'_'+str(n)
    return 'stage'+str(6-int(spare))+'_'+str(k)+'_'+str(n)
if __name__=='__main__':
    with open('SeedTables.lean','w') as out:
        print('''import Seeds

/- Jasonodomjr2 with ChatGPT. Representatives used in the direct
   degree-seven search. Separate checks verify orbit coverage. -/
namespace Packing43.Seeds

def word6 (a b c d e f : Fin 6) (j : Fin 6) : Fin 6 :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f
''',file=out)
        for spare,rows in fixed.items():
            for i,r in enumerate(rows):
                print(f'def {sname(spare,len(r),i)} : List Tail := {lw(r)}',file=out)
        print('end Packing43.Seeds',file=out)
