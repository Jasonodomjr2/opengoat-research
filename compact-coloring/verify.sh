#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$src"/*.lean "$build"/
cd "$build"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=2
ulimit -s 65536
lean --version
for mod in CompactColoring ColoringLanguage CompactReduction; do
  lean -o "$mod.olean" "$mod.lean"
  leanchecker -v "$mod"
done
lean --run Audit.lean | tee audit.txt
python3 - <<'PY'
from pathlib import Path
import re
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = re.findall(r"^#print axioms ([\w.]+)$", Path("Audit.lean").read_text(), re.M)
log = Path("audit.txt").read_text()
found = re.findall(r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
assert [name for name, _ in found] == expected, "missing axiom report"
for name, fields in found:
    extras = {x.strip() for x in fields.split(",") if x.strip()} - allowed
    assert not extras, (name, extras)
assert "PASS " in log, "missing test results"
print(f"PASS {len(found)} declaration axiom audits")
PY
