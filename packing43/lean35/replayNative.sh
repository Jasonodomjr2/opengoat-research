#!/usr/bin/env bash
# Jasonodomjr2 with ChatGPT. Run from this directory after the base modules.
set -eu -o pipefail
cd "$(dirname "$0")"
mkdir -p build
export LEAN_PATH="$PWD/build:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
build_search () {
  for mod in RunCore RunMasks RunExtra RunSearch; do
    echo "Compiling $mod"
    lean -j1 -c "build/$mod.c" -o "build/$mod.olean" "$mod.lean"
  done
  leanc -DLEAN_EXPORTING -O3 -shared -fPIC -o build/RunSearch.so \
    build/RunCore.c build/RunMasks.c build/RunExtra.c build/RunSearch.c
  tail -n +5 nativeOrder.txt | while read -r mod; do
    echo "Checking $mod"
    lean -j1 --plugin=./build/RunSearch.so -o "build/$mod.olean" "$mod.lean"
  done
}
cases () {
  xargs -r -n1 -P "${JOBS:-2}" bash -eu -c '
    echo "Evaluating $1"
    lean -j1 --plugin=./build/RunSearch.so -o "build/$1.olean" "$1.lean"
  ' _ < caseOrder.txt
  lean -j1 -o build/Exact43Native.olean Exact43Native.lean
}
replay () {
  while IFS= read -r mod; do
    leanchecker --verbose "$mod"
  done
}
case "${1:-all}" in
  core) build_search; replay < nativeOrder.txt ;;
  cases) cases; { cat caseOrder.txt; echo Exact43Native; } | replay ;;
  all) build_search; cases; { cat nativeOrder.txt caseOrder.txt; echo Exact43Native; } | replay ;;
  *) exit 2 ;;
esac
echo 'Checks passed.'
