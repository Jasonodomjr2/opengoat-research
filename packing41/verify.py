"""Check the public source archive, two constructions and saved evidence with Python 3."""
from collections import Counter
import csv
import hashlib
import itertools
from pathlib import Path
import re

root = Path(__file__).resolve().parent
def check(test, msg):
    if not test:
        raise SystemExit("FAILED: " + msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def manifest(path):
    entries = {}
    for line in (root / path).read_text(encoding="utf-8").splitlines():
        digest, key = line.split("  ", 1)
        check(re.fullmatch("[a-f0-9]{64}", digest) and key not in entries, line)
        check(not Path(key).is_absolute() and ".." not in Path(key).parts, key)
        entries[key] = digest
    return entries

entries = manifest("CHECKSUMS")
for key, digest in entries.items():
    check(sha(root / key) == digest, key)
print("Archive file hashes checked:", len(entries))

for name, expected in [("boisclair26.csv", {12:318, 14:7}),
                       ("found26_e6.csv", {12:319, 14:6})]:
    with (root / name).open(newline="") as f:
        rows = [list(map(int, a)) for a in csv.reader(f)]
    blocks = [set(a) for a in rows]
    check(len(rows) == 26 and all(len(a) == 7 for a in rows), name)
    check(all(len(b) == 7 and b <= set(range(41)) for b in blocks), name)
    counts = Counter(len(a ^ b) for a,b in itertools.combinations(blocks, 2))
    check(counts == expected, name)
    print(name, "distance distribution", dict(sorted(counts.items())))

srcs = {p.name: sha(p) for p in (root/"kernel/lean").glob("*.lean")}
certs = manifest("kernel/logs/core_cert_sha256.txt")
check(len(srcs) == 162 and len(certs) == 420, "source counts")
check(all(srcs[k] == certs[k] for k in srcs.keys() & certs.keys()), "overlap")
srcs.update(certs)
check(len(srcs) == 578 and srcs == manifest("evidence/lean-sources.sha256"), "module hashes")
names = {x[:-5] for x in srcs}
ev = root/"evidence"
closure = (ev/"final_closure.txt").read_text().splitlines()
check(len(closure) == len(set(closure)) == 542 and set(closure) <= names, "import list")
for ext in ("status", "out"):
    check({p.stem[7:] for p in ev.glob("replay_*." + ext) if p.stem != "replay_stale_run"} == names, ext)
for m in names:
    check((ev/(m+".log")).is_file(), "compiler log " + m)
    status = (ev/("replay_"+m+".status")).read_text().strip()
    check(re.fullmatch(re.escape(m) + " exit 0 seconds [0-9]+",status), status)
    check((ev/("replay_"+m+".out")).stat().st_size == 0, "replay output " + m)
for m,t in [("NoCoreFinal41","A_41_12_7"), ("NoCoreFinal41","noCore"), ("BridgeFive41","fivePencil")]:
    expected = "'FortyOne." + t + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
    check(expected in (ev/(m+".log")).read_text(encoding="utf-8").splitlines(), t)
print("578 saved replay successes and three axiom reports checked.")
print("Run bash build.sh to compile and replay the proofs afresh.")
