#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
echo "First central enumeration and plain rows"
g++ -std=c++17 -O3 -Wall -Wextra Acase/core.cpp -o "$d/core"
"$d/core" > "$d/raw" 2> "$d/corelog"
sort "$d/raw" > "$d/cores"
cmp "$d/corelog" Acase/cores.log
cmp "$d/cores" Aindependent/cores.txt
cat "$d/corelog"
g++ -std=c++17 -Wall -Wextra -O3 -fopenmp Acase/extend.cpp -o "$d/extend"
"$d/extend" "$d/rawrows" < "$d/cores" > "$d/counts" 2> "$d/log"
sort "$d/rawrows" > "$d/rows"
cmp "$d/log" Acase/counts.log
cmp "$d/counts" Acase/counts.txt
cmp "$d/rows" Acase/triples.txt
cat "$d/log"
echo "Second central enumeration and plain rows"
g++ -std=c++17 -O3 -Wall -Wextra Aindependent/walks.cpp -o "$d/walks"
"$d/walks" > "$d/walkcores" 2> "$d/wlog"
cmp "$d/wlog" Aindependent/walks.log
cmp "$d/cores" "$d/walkcores"
cat "$d/wlog"
echo "Direct verification of coverage by re-expansion"
g++ -std=c++17 -O3 -Wall -Wextra Aindependent/expand.cpp -o "$d/expand"
"$d/expand" < "$d/cores" > "$d/exp"
cmp "$d/exp" Aindependent/expand.log
cat "$d/exp"
g++ -std=c++17 -O3 -Wall -Wextra -fopenmp Vcheck/match.cpp -o "$d/match"
"$d/match" "$d/contrast" < "$d/walkcores" > "$d/alt" 2> "$d/altlog"
cmp "$d/altlog" Vcheck/check.log
cmp "$d/alt" Vcheck/witnesses.txt
cat "$d/altlog"
python3 Vcheck/verify.py "$d/alt" "$d/contrast" > "$d/verify"
cmp "$d/verify" Vcheck/verify.log
cat "$d/verify"
python3 compare.py "$d/counts" "$d/contrast" "$d/rows" "$d/alt"
echo "Tagged lines"
(cd Acomplete && sh check.sh "$d/rows") > "$d/tag"
cmp "$d/tag" Acomplete/checks.log
cat "$d/tag"
echo "Transpose check"
python3 Amath/bridge.py < "$d/counts" > "$d/dual"
cmp "$d/dual" Amath/bridge.log
cat "$d/dual"
python3 Acase/lean/generate.py "$d/rows" > "$d/Witnesses.lean"
cmp "$d/Witnesses.lean" Acase/lean/Witnesses.lean
echo 'Lean input regenerated and compared. Run Acase/lean/check.sh separately for kernel replay.'
