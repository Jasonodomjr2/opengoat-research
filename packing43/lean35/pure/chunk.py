import sys
sys.path.insert(0,'.')
from tables import word,sname
size=8200
small=440
head="""import PurePlan
import PureStages

/- Jasonodomjr2 with ChatGPT. Exclude the stated choices of a label
   class. Every split, cut and forced miss is checked in the kernel. -/
namespace Packing43.Sparse.Packing
open Seeds
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem joinPlan {D : List Tail} {b c : ℕ} {v : Tail} {yes no : Plan}
    {m n : ℕ} {L : List Tail}
    (left : audit D b c yes (m &&& compat v) (n-1) (v :: L) = true)
    (right : audit D b c no (eraseBit m v) n L = true) :
    audit D b c (.split v yes no) m n L = true := by
  rw [audit, left, right]
  rfl
"""
def parse(it):
    tok=next(it)
    if tok=="F":return (0,".few")
    if tok=="L":
        t=next(it);q=next(it);data=next(it)
        return (int(q),f"(.leaf {t} {q} {data})")
    v=word(int(tok));yes=parse(it);no=parse(it)
    return (1+yes[0]+no[0],f'(.split {v} {yes[1]} {no[1]})',v,yes,no)
def write(num,qty,batch):
    name=f"PureChunk{num:02d}"
    print(name,qty,len(batch))
    with open(name+'.lean','w') as out:
        print(head,file=out)
        for (n,k,j,b,c),p in batch:
            d=sname(False,k,j)
            def rec(p,tag,m,r,L):
                name=f"plan{n}_{k}_{j}{tag}"
                ok=f"ok{n}_{k}_{j}{tag}"
                st=f'audit {d} {b} {c} {name} {m} {r} {L} = true' if tag else f'verify {d} {n} {b} {c} {name} = true'
                if p[0]<=small:
                    print(f'def {name} : Plan := {p[1]}',file=out)
                    print(f'theorem {ok} : {st} := by decide +kernel',file=out)
                else:
                    _,_,v,y,a=p
                    rec(y,tag+'Y',f'({m} &&& compat {v})',r-1,f'({v} :: {L})')
                    rec(a,tag+'N',f'(eraseBit {m} {v})',r,L)
                    print(f'def {name} : Plan := .split {v} {name}Y {name}N',file=out)
                    print(f'theorem {ok} : {st} := by',file=out)
                    if not tag:print("  unfold verify",file=out)
                    print(f"  unfold {name}\n  exact joinPlan {ok}Y {ok}N",file=out)
            rec(p,'',f'(candidates {d})',n-k,'[]')
        print('end Packing43.Sparse.Packing',file=out)
    return name
batch=[];qty=0;names=[]
for line in open("pure/plans.txt"):
    tokens=line.strip().split()
    params=tuple(map(int,tokens[:5]))
    it=iter(tokens[5:]);plan=parse(it);assert next(it,None)==None
    if batch and qty+plan[0]>size:
        names.append(write(len(names),qty,batch));qty=0;batch=[]
    batch.append((params,plan));qty+=plan[0]
if batch:names.append(write(len(names),qty,batch))
with open('PureChunks.lean','w') as out:
    for name in names:print(f"import {name}",file=out)

