from tables import *
def permute(k,f,p):
    a,b,c,d,e,g=W[k]; m,n,o,r,s,t=p
    vals=bytearray(6)
    vals[m]=f[a]; vals[n]=f[b]; vals[o]=f[c]; vals[r]=f[d]; vals[s]=f[e]; vals[t]=f[g]
    return I[bytes(vals)]
@lru_cache(None)
def inv(f):
    return bytes(f.index(i) for i in range(6))
@lru_cache(None)
def disjoint(k,fin):
    x=W[k]
    return {i for i,y in enumerate(W[:4051 if fin else 720]) if all(a!=b for a,b in zip(x,y))}
def stages(spare):
    mode=6-int(spare)
    reps=[(0,)]
    for k in range(1,4+spare):
        rows=reps
        last=k==3+spare
        fin=spare and last
        ext=[]
        for d in rows:
            ext.append(sorted(set.intersection(*(disjoint(i,fin) for i in d))))
        wanted={tuple(sorted((*d,w))) for d,ws in zip(rows,ext) for w in ws}
        info={}
        reps=fixed[spare] if last else []
        def emit(i,d):
            for r in d:
                if r>=720:continue
                for f in W[:120 if spare else 720]:
                    p=bytes(f[x] for x in W[r])
                    src=tuple(sorted(permute(x,f,p) for x in d))
                    if src in wanted:
                        info[src]=(i,I[inv(f)],I[inv(p)])
                        wanted.remove(src)
        if last:
            for i,d in enumerate(reps):emit(i,d)
        else:
            while wanted:
                d=min(wanted)
                emit(len(reps),d)
                reps.append(d)
        assert not wanted
        print('stage',mode,k,'rows',len(rows),'children',sum(map(len,ext)),'orbits',len(reps),flush=True)
        yield k,rows,reps,ext,info
def main():
    with open('SymTables.lean','w') as out:
        print('''import Symmetry
import SeedTables

/- Jasonodomjr2 with ChatGPT. Each proposed extension has its target
   representative, mark permutation and place permutation. -/
namespace Packing43.Seeds''',file=out)
        for spare in (False,True):
            mode=6-int(spare)
            print(f'def {sname(spare,1,0)} : List Tail := {lw([0])}',file=out)
            print(f'def stage{mode}1 : Array (List Tail) := #[{sname(spare,1,0)}]',file=out)
            for k,rows,reps,ext,info in stages(spare):
                if k+1!=4+spare:
                    for i,d in enumerate(reps):
                        print(f'def {sname(spare,k+1,i)} : List Tail := {lw(d)}',file=out)
                print(f'def stage{mode}{k+1} : Array (List Tail) := #['+', '.join(sname(spare,k+1,i) for i,d in enumerate(reps))+']',file=out)
                for i,(d,ws) in enumerate(zip(rows,ext)):
                    lines=[]
                    for w in ws:
                        e,f,p=info[tuple(sorted((*d,w)))]
                        assert tuple(sorted(permute(x,W[f],W[p]) for x in (*d,w)))==reps[e]
                        lines.append(f'⟨{word(w)}, {e}, {word(f)}, {word(p)}⟩')
                    print(f'def cert{mode}{k}_{i} : List SymCert := [\n    '+',\n    '.join(lines)+']',file=out)
        print('end Packing43.Seeds',file=out)
if __name__=='__main__':main()
