import sys
from collections import defaultdict
sys.setrecursionlimit(10000)
plans=defaultdict(list)
def parse(it):
    op=next(it)
    if op=='F':return (0,'.few')
    if op=='L':return (0,'(.cap '+next(it)+')')
    if op=='B':
        t,q,x=int(next(it)),int(next(it)),next(it)
        return (0,f'(.band {t-1} {q} {x})')
    if op=='P':
        n=int(next(it))
        order=','.join(next(it) for _ in range(n))
        return (2,f'(.paint [{order}])')
    assert op=='S'
    v='a'+next(it);assert next(it)=='0'
    y=parse(it);n=parse(it)
    return (1+y[0]+n[0],f'(.split {v} {y[1]} {n[1]})',v,y,n)
for l in open('pure/grid10'):
    it=iter(l.split())
    tag=next(it);idx=int(next(it));assert idx==len(plans[tag])
    p=parse(it)
    assert not next(it,None)
    plans[tag].append(p)
head="""import GridCheck
import MixedStage{tag}

/- Jasonodomjr2 with ChatGPT. Finite exclusion of the
   indicated grid representatives by kernel reduction. -/
namespace Packing43.Mixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

private theorem joinPlan {{D : List TRow}} {{v : Atom}} {{yes no : Plan}}
    {{m n : ℕ}} {{L : List TRow}}
    (left : audit D yes (m &&& adj v.row) (n-1) (v.row :: L) = true)
    (right : audit D no (eraseBit m v.row) n L = true) :
    audit D (.split v yes no) m n L = true := by
  rw [audit,left,right]
  rfl
"""
def named(tag,i):return f'm{tag}_{i}'
def plist(tag,items):return '['+','.join(named(tag,i) for i in items)+']'
def join(xs):
    if len(xs)==1:return xs[0]
    n=len(xs)//2
    return '(appBlocked '+join(xs[:n])+' '+join(xs[n:])+')'
def blocks(seq,limit,extra=0):
    cur=[];qty=0
    for i,q in seq:
        if cur and qty+q+extra>limit:
            yield cur,qty
            cur=[];qty=0
        qty+=q+extra;cur.append(i)
    if cur:yield cur,qty
def write(tag,idx,items,qty):
    name=f'GridBatch{tag}_{idx:02d}'
    print(name,qty,len(items))
    size=18-sum(map(int,tag))
    with open(name+'.lean','w') as out:
        def say(msg):print(msg,file=out)
        say(head.format(tag=tag))
        tops=[]
        for group,_ in blocks(((i,plans[tag][i][0]) for i in items),260,2):
            ls=plist(tag,group)
            top='gt'+tag+'_'+str(group[0])
            tops.append(top)
            if len(group)==1 and plans[tag][group[0]][0]>400:
                i=group[0];d=named(tag,i)
                def rec(p,s,m,n,L):
                    name=f'gp{tag}_{i}{s}'
                    ok=f'go{tag}_{i}{s}'
                    st=f'audit {d} {name} {m} {n} {L} = true'
                    if p[0]<=400:
                        say(f'def {name} : Plan := {p[1]}')
                        say(f'theorem {ok} : {st} := by decide +kernel')
                    else:
                        _,_,v,y,a=p
                        rec(y,s+'Y',f'({m} &&& adj {v}.row)',n-1,f'({v}.row :: {L})')
                        rec(a,s+'N',f'(eraseBit {m} {v}.row)',n,L)
                        say(f'def {name} : Plan := .split {v} {name}Y {name}N')
                        say(f'theorem {ok} : {st} := joinPlan {ok}Y {ok}N')
                rec(plans[tag][i],'',f'(candidates {d})',size,'[]')
                say(f'theorem {top} : Blocked {ls} := by')
                say(f'  intro E h\n  obtain rfl := List.mem_singleton.mp h\n  refine ⟨gp{tag}_{i}, ?_⟩\n  rw [verify,Bool.and_eq_true]\n  refine ⟨by decide +kernel, ?_⟩\n  exact go{tag}_{i}')
            else:
                ps='['+','.join(plans[tag][i][1] for i in group)+']'
                say(f'def p{top} : List Plan := {ps}')
                say(f'theorem {top} : Blocked {ls} := checked p{top} (by decide +kernel)')
        what=f'block311_{idx}.toList' if tag=='311' else plist(tag,items)
        say(f'theorem valid{tag}_{idx} : Blocked {what} := {join(tops)}')
        say('end Packing43.Mixed')
    return name
entries=[]
blocksByTag={}
for tag,arr in plans.items():
    if tag=='311':
        sets=[(list(range(i,min(i+256,len(arr)))),sum(p[0] for p in arr[i:i+256])) for i in range(0,len(arr),256)]
    else:
        sets=list(blocks(((i,p[0]) for i,p in enumerate(arr)),3800,2))
    blocksByTag[tag]=len(sets)
    for i,(items,qty) in enumerate(sets):
        name=write(tag,i,items,qty)
        entries.append((name,tag,qty))
with open('GridBatches.lean','w') as out:
    for name,tag,q in entries:print('import '+name,file=out)
    print('namespace Packing43.Mixed\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0',file=out)
    for tag,n in blocksByTag.items():
        ll=[f'valid{tag}_{i}' for i in range(n)]
        print(f'theorem all{tag} : Blocked stage{tag}.toList := by',file=out)
        if tag=='311':print(f'  simp only [stage311, Array.toList_append]',file=out)
        expr=join(ll)
        if tag=='311':
            expr=ll[0]
            for x in ll[1:]:expr='(appBlocked '+expr+' '+x+')'
        print('  exact '+expr,file=out)
    print('end Packing43.Mixed',file=out)
for i in range(4):
    with open('pure/list'+str(i),'w') as out:
        for stage in [False,True]:
            for name,tag,qty in [e for e in entries if (e[1]=='311')==stage][i::4]:
                print(name+'.lean',file=out)

