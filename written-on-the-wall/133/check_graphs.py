"""Check Conjecture 133 on specified finite graph families. Python 3.10+."""
from collections import Counter
from itertools import combinations
import random


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def connect(adj, u, v):
    assert u != v
    adj[u] |= 1 << v
    adj[v] |= 1 << u


def hoffman_singleton():
    g = [0] * 50
    for i in range(5):
        for j in range(5):
            connect(g, 5*i+j, 5*i+(j+1)%5)
            connect(g, 25+5*i+j, 25+5*i+(j+2)%5)
            for h in range(5):
                connect(g, 25+5*i+j, 5*h+(j+i*h)%5)
    assert all(n.bit_count() == 7 for n in g)
    return g


def projective_graph(q, incidence):
    # Canonical representatives of one-dimensional subspaces of F_q^3.
    pts = [(1,x,y) for x in range(q) for y in range(q)]
    pts += [(0,1,y) for y in range(q)] + [(0,0,1)]
    n = len(pts)
    g = [0] * (2*n if incidence else n)
    for i, x in enumerate(pts):
        for j, y in enumerate(pts):
            if (incidence or i < j) and sum(a*b for a,b in zip(x,y)) % q == 0:
                connect(g,i,j+n if incidence else j)
    return g


def square_free(g):
    return all((a & b).bit_count() <= 1 for a,b in combinations(g, 2))


def induced(g, active):
    index = list(vertices(active))
    renumber = {old:i for i,old in enumerate(index)}
    return [sum(1 << renumber[x] for x in vertices(g[v] & active)) for v in index]


def add_tail(g, length):
    result = g[:] + [0] * length
    prev = 0
    for v in range(len(g),len(result)):
        connect(result,prev,v)
        prev = v
    return result


def radius(g):
    n = len(g)
    full = (1 << n)-1
    if any(d.bit_count() == n-1 for d in g):
        return 1
    best = n
    for v in range(n):
        visited = (1 << v) | g[v]
        frontier = g[v]
        for dist in range(2,best):
            reached = 0
            for u in vertices(frontier):
                reached |= g[u]
            frontier = reached & ~visited
            if not frontier:
                raise ValueError("disconnected input")
            visited |= frontier
            if visited == full:
                best = dist
                break
        if best == 2:
            break
    return best


def induced_path(g, length):
    def grow(path, available):
        if len(path) == length:
            return path
        last = path[-1]
        options = g[last] & available
        remaining = available & ~g[last]
        for u in vertices(options):
            answer = grow(path + (u,), remaining)
            if answer is not None:
                return answer
        return None
    for v in range(len(g)):
        answer = grow((v,), ((1 << len(g))-1) ^ (1 << v))
        if answer is not None:
            return answer
    return None


def verify(g, name, counts, triangle_free=False):
    # In a C4-free graph the edges of each neighborhood form a matching.
    degrees = sum(x.bit_count() for x in g)
    twice_local_triangles = 0 if triangle_free else sum(
        (neighbors & g[u]).bit_count()
        for neighbors in g for u in vertices(neighbors))
    k = (degrees - twice_local_triangles//2) // len(g)
    r = radius(g)
    witness = induced_path(g, r+k)
    assert witness and len(set(witness)) == r+k, (name,r,k,g)
    for i,j in combinations(range(r+k),2):
        assert bool(g[witness[i]] & (1 << witness[j])) == (j == i+1)
    counts[r,k] += 1


def main():
    hs = hoffman_singleton()
    assert square_free(hs)
    assert all((hs[i] & hs[j]).bit_count() == int(not (hs[i] & (1 << j)))
               for i,j in combinations(range(50),2))
    full = (1 << 50)-1
    results = {}
    for category in ("Hoffman–Singleton deletions", "Hoffman–Singleton deletions plus tails",
                     "projective graphs and perturbations"):
        results[category] = Counter()
    for count in range(4):
        for removed in combinations(range(50),count):
            g = induced(hs,full ^ sum(1 << i for i in removed))
            verify(g,removed,results["Hoffman–Singleton deletions"],True)
            if count <= 2:
                for length in (2,4,6):
                    verify(add_tail(g,length),(removed,length),
                           results["Hoffman–Singleton deletions plus tails"],True)
    rng = random.Random(133)
    for q in (3,5,7,11):
        for incidence in (False,True):
            original = projective_graph(q,incidence)
            assert square_free(original)
            for i in range(15):
                count = min(i,len(original)//10)
                removed = rng.sample(range(len(original)),count)
                active = ((1 << len(original))-1) ^ sum(1 << j for j in removed)
                g = induced(original,active)
                for length in (0,2,4,6):
                    verify(add_tail(g,length),(q,incidence,removed,length),
                           results["projective graphs and perturbations"],incidence)
    total = Counter()
    for name,counts in results.items():
        total.update(counts)
        print(f"{name}: {sum(counts.values())}")
    print(f"Total graph instances: {sum(total.values())}")
    print(f"Instances with k >= 4 and radius <= k: {sum(v for (r,k),v in total.items() if 4 <= k and r <= k)}")
    print("Counts by (radius, k):")
    for pair,value in sorted(total.items()):
        print(pair,value)


if __name__ == "__main__":
    main()
