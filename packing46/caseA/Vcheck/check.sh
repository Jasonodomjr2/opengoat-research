#!/bin/sh
set -eu
input="${1:-../Aindependent/cores.txt}"
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
g++ -Wall -Wextra -O3 -std=c++17 -fopenmp match.cpp -o "$d/match"
LC_ALL=C sort "$input" > "$d/cores.txt"
(cd "$d" && echo 'f7f8afb26c2205b1b86223d0fc23b5403ff298ac77b30490115aa47bdda83709  cores.txt' | sha256sum -c -)
"$d/match" "$d/counts.txt" < "$d/cores.txt" > "$d/witnesses.txt" 2> "$d/check.log"
(cd "$d" && echo 'aeec292418f4d4676496dab6e00c65b81853b62e353c8e17c621062788ee6aa1  counts.txt' | sha256sum -c -)
cmp check.log "$d/check.log"
cmp witnesses.txt "$d/witnesses.txt"
cat "$d/check.log"
python3 verify.py "$d/witnesses.txt" "$d/counts.txt" > "$d/verify.log"
cmp verify.log "$d/verify.log"
cat "$d/verify.log"
