#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp search.cpp -o "$d/search"
"$d/search" "$d/details" < ../bshape/cores.txt > "$d/arrays.txt" 2> "$d/search.log"
(cd "$d" && echo '7ab69274b9c71e8eb8a66b3211e41b412b8675e523526810c2e38a04de940ca4  details' | sha256sum -c -)
cmp "$d/arrays.txt" arrays.txt
diff -u search.log "$d/search.log"
python3 verify.py "$d/arrays.txt" > "$d/verify.log"
diff -u verify.log "$d/verify.log"
python3 forced.py "$d/arrays.txt" > "$d/forced.log"
diff -u forced.log "$d/forced.log"
cat "$d/search.log" "$d/verify.log" "$d/forced.log"
if [ -f ../bcross/latin.txt ]; then
    "$d/search" < ../bcross/latin.txt > "$d/altarrays.txt" 2> "$d/alternate.log"
    cmp "$d/altarrays.txt" altarrays.txt
    diff -u alternate.log "$d/alternate.log"
    python3 verify.py "$d/altarrays.txt" > "$d/altverify.log"
    diff -u altverify.log "$d/altverify.log"
    cat "$d/alternate.log" "$d/altverify.log"
fi
