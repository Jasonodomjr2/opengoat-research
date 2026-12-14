#!/bin/sh
set -eu
input=${1:?pass the path to the plain-array list}
here=$(dirname "$0")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra "$here/finish.cpp" -o "$tmp/finish"
g++ -O3 -std=c++17 -Wall -Wextra "$here/selftest.cpp" -o "$tmp/selftest"
"$tmp/selftest"
echo "Fast filter"
"$tmp/finish" < "$input"
echo "Exact search without the fast filter"
"$tmp/finish" --full < "$input"
echo "Independent Cartesian product check"
python3 "$here/direct.py" < "$input"
