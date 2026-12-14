#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ulimit -s 131072
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
python3 -B generate.py arrays.txt > "$tmp/CliqueCases.lean" 2> "$tmp/CliqueCases.log"
cmp CliqueCases.lean "$tmp/CliqueCases.lean"
cmp CliqueCases.log "$tmp/CliqueCases.log"
python3 -B generate.py arrays.txt --search > "$tmp/alternate.lean" 2> "$tmp/alternate.log"
lean --version
for m in Base46 Bounds46 CliqueCover CliqueCases; do
    echo "Compiling $m"
    lean -o "$tmp/$m.olean" "$m.lean"
    (cd "$tmp" && leanchecker --verbose --imports "$m")
done
echo 'All four modules passed Lean kernel replay.'
