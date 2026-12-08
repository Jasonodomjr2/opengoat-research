#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
lean --version
(cd .. && lean -o "$build_dir/OrderedColorCount.olean" OrderedColorCount.lean)
for module in PinnedCount Instances Reductions Sparse Orbits Replay; do
  lean -o "$build_dir/$module.olean" "$module.lean"
done
lean Audit.lean
lean --run Replay.lean
