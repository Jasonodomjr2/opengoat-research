#!/bin/sh
set -eu
input=${1:-../Acase/triples.txt}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
g++ -O3 -std=c++17 complete.cpp -o "$d/complete"
g++ -O3 -std=c++17 selftest.cpp -o "$d/selftest"
"$d/selftest"
echo 'C++ local check with exact fallback'
"$d/complete" < "$input"
echo 'C++ full search without local check'
"$d/complete" --full < "$input"
echo 'Python product check'
python3 direct.py < "$input"
