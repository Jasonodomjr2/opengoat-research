#!/usr/bin/env bash
# From the archive root, run: bash build.sh
# For the offline generation and hash check only, run: bash build.sh --generate-only
set -euo pipefail
cd -- "$(dirname -- "$0")"
jobs=${JOBS:-2}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || { echo 'JOBS must be a positive integer' >&2; exit 2; }
[[ $# == 0 || ( $# == 1 && $1 == --generate-only ) ]] || {
    echo 'Usage: bash build.sh [--generate-only]' >&2; exit 2
}

# Isolate every run from pre-existing compiled modules, dependencies and logs.
work=$(mktemp -d "$PWD/build41.XXXXXXXX")
echo "New work directory: $work"
mkdir -p "$work"/{kernel/{lean,logs},logs}
cp logs/{class3_reps.json,ledgerX_two.jsonl} "$work/logs/"
cp kernel/logs/{cover_certificates.json,core_cert_sha256.txt} "$work/kernel/logs/"
cp kernel/{build_all,gen_chart,gen_core_cert,proto_v3}.py "$work/kernel/"
cp kernel/lean/{*.lean,lean-toolchain,lakefile.toml,lake-manifest.json} "$work/kernel/lean/"
cd "$work/kernel"
for root in 4 3; do
    python3 -I gen_core_cert.py lean "$root" 200000
done
cd lean
[[ $(wc -l < ../logs/core_cert_sha256.txt) -eq 420 ]]
sha256sum --check --strict --quiet ../logs/core_cert_sha256.txt
sha256sum --check --strict --quiet "$work/../evidence/lean-sources.sha256"
sources=(*.lean)
[[ ${#sources[@]} == 578 ]]
echo 'Verified 420 certificate hashes. The complete project contains 578 modules.'
if [[ ${1:-} == --generate-only ]]; then
    echo 'Generation only. No Lean proof has been checked in this run.'
    exit 0
fi

# Lake uses the committed manifest. Do not update the dependency versions.
export PATH="$HOME/.elan/bin:$PATH"
unset ELAN_TOOLCHAIN LEAN_SYSROOT LEAN_PATH LEAN_SRC_PATH
lean --version | tee ../logs/lean-version.txt
grep -Fq 'version 4.36.0,' ../logs/lean-version.txt
checker="$(lean --print-prefix)/bin/leanchecker"
[[ -x "$checker" ]] || checker=$(command -v leanchecker)
lake exe cache get
cmp lake-manifest.json "$work/../kernel/lean/lake-manifest.json"
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
echo "Compiling all modules with $jobs workers. Progress in $work/kernel/logs/build_all.log"
python3 -I ../build_all.py "$jobs"
for src in "${sources[@]}"; do
    [[ -s ${src%.lean}.olean ]] || { echo "Missing compiled module for $src" >&2; exit 1; }
done
for theorem in noCore A_41_12_7; do
    grep -Fx "'FortyOne.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" ../logs/NoCoreFinal41.log
done

echo "Replaying all 578 project modules against their imports with $jobs workers."
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$lp:$PWD"
printf '%s\0' "${sources[@]%.lean}" | xargs -0 -n1 -P "$jobs" bash -c '
    "$1" "$2" > "../logs/replay_$2.out" 2>&1
    rc=$?
    printf "%s exit %s\n" "$2" "$rc" > "../logs/replay_$2.status"
    if (( rc != 0 )); then echo "Replay failed for $2" >&2; exit 1; fi
' replay "$checker"
for m in "${sources[@]%.lean}"; do
    grep -Fxq "$m exit 0" "../logs/replay_$m.status"
done
echo "Verified FortyOne.A_41_12_7. Replayed 578 project modules. Logs in $work/kernel/logs"
