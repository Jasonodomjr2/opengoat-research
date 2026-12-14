#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -Wall -Wextra -O3 walks.cpp -o "$tmp/walks"
"$tmp/walks" > "$tmp/cores.txt" 2> "$tmp/walks.log"
diff -u walks.log "$tmp/walks.log"
cat "$tmp/walks.log"
echo "f7f8afb26c2205b1b86223d0fc23b5403ff298ac77b30490115aa47bdda83709  $tmp/cores.txt" | sha256sum -c -
if [ -e cores.txt ]; then cmp "$tmp/cores.txt" cores.txt; fi
