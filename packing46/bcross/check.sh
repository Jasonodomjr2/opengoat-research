#!/bin/sh
set -eu
input=${1:-../bshape/cores.txt}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra latin.cpp -o "$d/latin"
"$d/latin" "$input" > "$d/latin.txt" 2> "$d/actual.log"
diff -u comparison.log "$d/actual.log"
cat "$d/actual.log"
cp latin.sha256 "$d/"
(cd "$d" && sha256sum -c latin.sha256)
