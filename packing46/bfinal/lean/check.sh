#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ulimit -s 131072
export LEAN_NUM_THREADS=1
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
python3 generate.py ../../bsecond/arrays.txt > "$tmp/Certificates.lean" 2> "$tmp/Certificates.log"
cmp Certificates.lean "$tmp/Certificates.lean"
cmp Certificates.log "$tmp/Certificates.log"
lean --version
for m in Base46 Bounds46 Cover Certificates; do
    echo "Compiling $m"
    lean -o "$tmp/$m.olean" "$m.lean"
    (cd "$tmp" && leanchecker --verbose --imports "$m")
done
echo 'All four modules passed Lean kernel replay.'
