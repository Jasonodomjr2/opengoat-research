#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
ulimit -s 131072
export LEAN_NUM_THREADS=1 LEAN_PATH="$d"
python3 generate.py ../triples.txt > "$d/Witnesses.lean"
cmp "$d/Witnesses.lean" Witnesses.lean
lean --version
for m in Terminal Witnesses; do
    echo "Compiling $m"
    lean -o "$d/$m.olean" "$m.lean"
    leanchecker --verbose --imports "$m"
done
echo "Both Lean modules passed kernel replay."
