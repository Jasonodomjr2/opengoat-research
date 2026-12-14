"""Exercise the same permutation search at a relaxed limit and verify its output."""
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

source = Path(__file__).with_name("unified.cpp").read_text()
# Restrict to a deterministic positive-control case. Allow 15 instead of 11
# uncovered pairs and enlarge the cost histogram to match.
for before, after in (
    ("hist[12]", "hist[16]"),
    ("for(target=11;", "for(target=17;"),
    ("for(int k=3;k<=", "for(int k=6;k<="),
    ("target==17?11:target-7", "target==17?15:target-7"),
    ('printf("found 17 permutation tails with <=11 uncovered pairs\\n");exit(2);', '''
                    for(int i=0;i<n;i++){
                        printf("%d",cls[i]);
                        for(int j:rows[pick[i]])printf("%d",j);
                        puts("");
                    }
                    exit(2);'''),
):
    if source.count(before) != 1:
        raise RuntimeError("Control source transformation did not match")
    source = source.replace(before, after)
with tempfile.TemporaryDirectory() as folder:
    src, exe = (Path(folder)/name for name in ("control.cpp", "control"))
    src.write_text(source)
    subprocess.run(["g++","-O3","-std=c++20",str(src),"-o",str(exe)], check=True)
    result = subprocess.run([str(exe), "2"], text=True, capture_output=True)
if result.returncode != 2:
    raise ValueError("Expected a candidate at the relaxed limit")
outside = [r for r in result.stdout.splitlines() if r.isdigit() and len(r) == 7]
rows = ["5" + str(i)*6 for i in range(6)] + outside
if len(rows) != 23 or any(not set(r) <= set("012345") for r in rows):
    raise ValueError("Wrong number of rows or symbol out of range")
counts = [sum(a==b for a,b in zip(x,y)) for x,y in combinations(rows,2)]
if max(counts) > 1 or counts.count(0) != 15:
    raise ValueError("Unexpected pair counts in the control")
print("Verified all 253 pairs on 23 rows. Exactly 15 are uncovered.")
print(*rows, sep="\n")
