from symtables import *
import inspect
s=inspect.getsource(stages).replace('stages(spare)','purestages(spare)').replace('reps=[(0,)]','reps=fixed[False]').replace('range(1,4+spare)','range(4,6)').replace('last=k==3+spare','last=False')
exec(s)
with open("pure/stages.txt","w") as data,open('PureStages.lean','w') as out:
    print('''import OrbitCover
/- Jasonodomjr2 with ChatGPT. Extend the all-permutation
   representatives to full label classes of size five and six. -/
namespace Packing43.Seeds
set_option maxHeartbeats 0
set_option maxRecDepth 10000''',file=out)
    def save(ds):
        for d in ds:print(len(d),*d,file=data)
    for k,rows,reps,ext,info in stages(False):
        if k==3: save(rows); save(reps)
    for k,rows,reps,ext,info in purestages(False):
        save(reps)
        for i,d in enumerate(reps):
            print(f'def {sname(False,k+1,i)} : List Tail := {lw(d)}',file=out)
        print(f'def stage6{k+1} : Array (List Tail) := #['+', '.join(sname(False,k+1,i) for i,d in enumerate(reps))+']',file=out)
        for i,(d,ws) in enumerate(zip(rows,ext)):
            lines=[]
            for w in ws:
                e,f,p=info[tuple(sorted((*d,w)))]
                assert tuple(sorted(permute(x,W[f],W[p]) for x in (*d,w)))==reps[e]
                lines.append(f'⟨{word(w)}, {e}, {word(f)}, {word(p)}⟩')
            print(f'def cert6{k}_{i} : List SymCert := [\n    '+',\n    '.join(lines)+']',file=out)
            print(f'theorem checked6{k}_{i} : checkStep false false {sname(False,k,i)} stage6{k+1} cert6{k}_{i} = true := by decide +kernel',file=out)
        print(f'theorem cover6{k} : coverage false false stage6{k} stage6{k+1} := by\n  unfold coverage\n  simp only [Array.mem_def]\n  exact',file=out)
        for i,d in enumerate(rows):
            print(f'    List.forall_mem_cons.mpr ⟨⟨cert6{k}_{i},checked6{k}_{i}⟩,',file=out)
        print('    List.forall_mem_nil _'+'⟩'*len(rows),file=out)
    print('end Packing43.Seeds',file=out)
