#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ $# != 2 ]]; then
  echo "Usage: bash verify.sh /path/to/compact-coloring /path/to/upstream/lean/PEqualNP/Outside" >&2
  exit 2
fi
compact=$(cd -- "$1" && pwd)
outside=$(cd -- "$2" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp "$compact"/{CompactColoring,ColoringLanguage,CompactReduction}.lean "$build/"
cp "$src"/*.lean "$build/"
cd "$build"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
ulimit -s 65536
lean --version
for mod in CompactColoring ColoringLanguage CompactReduction WalkBridge DiamondWalks MycielskiRepair PinTemplates RegressionPair ObstructionFilter; do
  lean -j1 -o "$mod.olean" "$mod.lean"
  leanchecker -v "$mod"
done
lean -j1 Audit.lean | tee axioms.txt
python3 - <<'CHECK'
from pathlib import Path
import re
lines = Path("axioms.txt").read_text().splitlines()
reports = [line for line in lines if "depends on axioms:" in line or "does not depend on any axioms" in line]
expected = Path("Audit.lean").read_text().count("#print axioms")
if len(reports) != expected:
    raise SystemExit(f"Expected {expected} axiom reports, saw {len(reports)}")
for report in reports:
    match = re.search(r"depends on axioms: \[(.*?)\]", report)
    if match and set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom: {report}")
CHECK
python3 "$src/check_masks.py" "$outside"
