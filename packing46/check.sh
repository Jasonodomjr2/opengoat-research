#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
echo 'Pivot verification'
python3 pivot/pivot.py > "$d/large"
cmp "$d/large" pivot/pivot.log
cat "$d/large"
python3 btheory/pivot.py > "$d/small"
cmp "$d/small" btheory/pivot.log
cat "$d/small"
echo 'Case A'
sh caseA/check.sh > "$d/A"
cmp "$d/A" caseA/Search.log
cat "$d/A"
echo 'Case B'
sh bshape/check.sh
(cd bcross && sh check.sh ../bshape/cores.txt && sha256sum -c latin.sha256)
sh bsecond/check.sh
sh bcheck/check.sh
sh bfinal/check.sh bsecond/arrays.txt > "$d/certs"
cmp "$d/certs" bfinal/checks.log
cat "$d/certs"
python3 lower.py
cmp Astrength/arrays.txt caseA/Acase/triples.txt
python3 last.py caseA/Acase/triples.txt bsecond/arrays.txt > "$d/last"
cmp last.log "$d/last"
cat "$d/last"
echo 'All candidate lists, computational checks and expected counts agree.'
