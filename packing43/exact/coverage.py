"""Audit the common starting cases by orbit traversal and exhaustive tail tests.
Run with Python 3.10+ and g++ supporting C++20 and OpenMP. No extra modules.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
IDENTITY = tuple(range(6))
PERMS = list(permutations(IDENTITY))
DERANGEMENTS = [row for row in PERMS if all(a != b for a,b in enumerate(row))]
SWAPS = [tuple(b if k == a else a if k == b else k for k in IDENTITY)
         for a,b in zip(range(1,5),range(2,6))]
SOURCES = ['lemma/unified.cpp','exact/audit/audit.cpp','arrays24/all.cpp',
           'exact/extension/search.cpp','exact/extension/triples.cpp','exact/extension/pairs.cpp']

def normalize(table):
    """Sorting the columns restores the new top row to 012345."""
    columns = sorted(zip(*table))
    normalized = tuple(zip(*columns))
    assert normalized[0] == IDENTITY
    return (IDENTITY,*sorted(normalized[1:]))

def neighbors(table):
    for i in range(1,len(table)):
        yield normalize((table[i],*table[:i],*table[i+1:]))
    for swap in SWAPS:
        yield normalize(tuple(tuple(swap[k] for k in row) for row in table))

def census(size):
    """Explore a graph generated only by row exchanges and adjacent symbol swaps."""
    universe = {(IDENTITY,*rest) for rest in combinations(DERANGEMENTS,size-1)
                if all(len(set(col)) == size for col in zip(IDENTITY,*rest))}
    unseen = set(universe)
    components = []
    while unseen:
        start = unseen.pop()
        queue = [start]
        for table in queue:
            for neighbor in neighbors(table):
                assert neighbor in universe
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    queue.append(neighbor)
        components.append((min(queue),len(queue)))
    components.sort()
    assert sum(n for _,n in components) == len(universe)
    print(size,'rows:',len(universe),'normalized cases,',len(components),'components.',
          'Size histogram',sorted(Counter(n for _,n in components).items()),flush=True)
    return [tuple(PERMS.index(row) for row in table) for table,_ in components]

def tail_matrix():
    # Generate tails by filtering all 6^6 words, then encode each as 6 of 36 bits.
    plain = [row for row in product(IDENTITY,repeat=6)
             if all(row.count(d) <= 1 for d in range(1,6))]
    words = PERMS + [row for row in plain if row.count(0) > 1]
    assert len(words)==4051 and set(plain)==set(words)
    masks = [sum(1 << (i*6+d) for i,d in enumerate(row)) for row in words]
    matrix = b''.join(bytes((a & b).bit_count() for b in masks) for a in masks)
    print(len(words),'tails and',len(matrix),'ordered agreement counts.',flush=True)
    return b''.join(bytes(row) for row in words) + bytes(row.count(0) for row in words) + matrix

PROBE = r'''
#define main packed_program_main
#include "SEARCH_FILE"
#undef main
int main(){
    init();
    const auto representatives = seeds();
    for (const auto& tail : rows) for (int d : tail) putchar(d);
    for (int d : zeros) putchar(d);
    fwrite(agr,1,sizeof(agr),stdout);
    for (const auto& t : representatives) printf("%d %d %d\n",t[0],t[1],t[2]);
    return 0;
}
'''

def main():
    if not __debug__:
        raise SystemExit('Enable assertions.')
    triples = census(3)
    pairs = [(*p,-1) for p in census(2)]
    assert len(triples)==40 and len(pairs)==5
    prefix = tail_matrix()
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d)/'probe'
        wrapper = Path(d)/'probe.cpp'
        for source in SOURCES:
            # The included main is never called. Restore the C++ implicit main return.
            src = ROOT / source
            code,brace,_ = src.read_text().rpartition('}')
            assert brace and not _.strip()
            local = Path(d)/'search-source.cpp'
            local.write_text(code + '\nreturn 0;\n}\n')
            wrapper.write_text(PROBE.replace('SEARCH_FILE',local.name))
            subprocess.run(['g++','-O2','-std=c++20','-fopenmp','-I',str(src.parent),
                            str(wrapper),'-o',str(exe)],check=True)
            result = subprocess.check_output([exe])
            assert result.startswith(prefix), source
            seeds = [tuple(map(int,l.split())) for l in result[len(prefix):].splitlines()]
            assert seeds == triples + (pairs if source.startswith('exact/extension/') else []), source
            print(source,'matches all tables and',len(seeds),'seeds.',flush=True)
    print('PASS for initial coverage and agreement tables.')

if __name__=='__main__':
    main()
