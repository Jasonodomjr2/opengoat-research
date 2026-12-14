#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-3}
g++ -std=c++17 -Wall -Wextra -O3 -fopenmp color.cpp -o "$d/color"
"$d/color" "$d/rows" "$d/detail" < ../bshape/cores.txt > "$d/color.log"
cmp "$d/color.log" color.log
cat "$d/color.log"
(cd "$d" && echo '7ab69274b9c71e8eb8a66b3211e41b412b8675e523526810c2e38a04de940ca4  detail' | sha256sum -c -)
python3 compare.py "$d/rows" ../bsecond/arrays.txt
"$d/color" "$d/alt" "$d/alt-detail" < ../bcross/latin.txt
python3 compare.py "$d/alt" ../bsecond/altarrays.txt
