#!/bin/sh
set -eu
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
python3 pivot.py > "$dir/pivot.log"
cmp "$dir/pivot.log" pivot.log
cat "$dir/pivot.log"
export LEAN_NUM_THREADS=1 LEAN_PATH="$dir"
ulimit -s 131072
lean --version
lean -o "$dir/PivotArithmetic.olean" PivotArithmetic.lean
leanchecker --verbose --imports PivotArithmetic
echo 'Pivot arithmetic passed kernel replay.'
