#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
g++ -Wall -Wextra -O3 -std=c++17 cores.cpp -o "$d/cores"
"$d/cores" > "$d/cores.txt" 2> "$d/cores.log"
diff -u cores.log "$d/cores.log"
cat "$d/cores.log"
(cd "$d" && echo "f297c87f70c534e583dff34880d71e418958a23d3afcbdc1d768eea345b2d92f  cores.txt" | sha256sum -c -)
if [ -e cores.txt ]; then cmp cores.txt "$d/cores.txt"; fi
python3 audit.py < "$d/cores.txt" > "$d/audit.log"
diff -u audit.log "$d/audit.log"
cat "$d/audit.log"
