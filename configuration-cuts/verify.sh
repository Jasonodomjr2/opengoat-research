#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -s 131072
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
lean --version
for m in CutInequality ConfigCut MinStar
do
    echo "Compiling $m"
    lean -o "$out/$m.olean" "$m.lean"
    (cd "$out" && leanchecker --verbose --imports "$m")
done
echo "All three proof modules compiled and passed kernel replay."
