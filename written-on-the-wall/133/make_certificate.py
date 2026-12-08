"""Build explicit path or four-cycle witnesses for the Lean case check."""
from check_graphs import connect, induced_path, vertices
from itertools import combinations
from pathlib import Path

bins = [[144,145,152,153],[34,38,98,102,132,196],[72,76,200,204],[17,66,140],
        [19,36,49,136],[33,35,68,70,100],[18,137],[9,25,50,51]]
types = [1 << i for i in range(6)] + [(1 << i) | (1 << ((i+1)%6)) for i in range(6)]


def cycle(n, size):
    g = [0]*size
    for v in range(n):
        connect(g,v,(v+1)%n)
    return g


def graph(kind,a,b,linked):
    n = 6 if kind == "hex" else 8
    g = cycle(n,14 if n==6 else (9 if kind=="one" else 10))
    for t in vertices(a):
        connect(g,n,t)
    if kind != "one":
        for t in vertices(b):
            connect(g,n+1,t)
        if linked:
            connect(g,n,n+1)
    if n == 6:
        for i in range(6):
            if (1 << i) not in (a,b):
                connect(g,8+i,i)
    return g


def witness(key):
    g=graph(*key)
    for i,j in combinations(range(len(g)),2):
        common=list(vertices(g[i]&g[j]))
        if len(common)>=2:
            return [i,common[0],j,common[1]]
    w=induced_path(g,8)
    assert w is not None,key
    return list(w)


def lean(xs):return str(xs).replace(' ','')


def main():
    src=Path(__file__).with_name('CycleCases.template').read_text()
    groups=[]
    for h in range(16):
        groups.append((f'oneKeys {h}',[("one",m,0,False) for m in range(16*h,16*h+16)
                                     if m and all(m not in b for b in bins)]))
    for i,group in enumerate(bins):
        groups.append((f'twoKeys {i}',[("two",a,b,e) for a in group for b in group
                                       if a<=b for e in (False,True)]))
    for i,a in enumerate(types):
        groups.append((f'hexKeys {i}',[("hex",a,b,True) for b in types if a!=b or a.bit_count()!=1]))
    for i,(key,entries) in enumerate(groups):
        name=f'check{i}'
        src+=f'\ntheorem {name} : valid ({key}) {lean([witness(sc) for sc in entries])} = true := by decide\n'
    src+='\n#print axioms check0\n#print axioms check35\nend WOW133.Cycles\n'
    Path(__file__).with_name('CycleCases.lean').write_text(src)
    print(sum(len(rows) for _,rows in groups),'finite witnesses')


if __name__=='__main__':main()
