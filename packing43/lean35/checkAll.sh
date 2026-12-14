#!/usr/bin/env bash
# Run with "lake env bash checkAll.sh" using the provided toolchain and dependency pin.
set -eu -o pipefail
cd "$(dirname "$0")"
mkdir -p build
export LEAN_PATH="$PWD/build:${LEAN_PATH:-}"
while IFS= read -r mod; do
  echo "Checking $mod"
  lean -j1 -o "build/$mod.olean" "$mod.lean"
done < orderAll.txt
if [ "${1-}" = "--replay" ]; then
  while IFS= read -r mod; do
    echo "Replaying $mod"
    leanchecker --verbose "$mod"
  done < orderAll.txt
fi
echo 'Checks passed.'
