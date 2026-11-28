#!/usr/bin/env bash
# Verify the Xu proof using the pinned public Riemann toolchain and runtime.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
install=$(realpath "${1:?usage: bash verify.sh PATH_TO_TOOLCHAIN_AND_RUNTIME}")
lean="$install/lean/bin/lean"
runtime="$install/runtime"
expected=eb6cafb7290e8bd5f2937522d8d804f58f02bafc
[[ $("$lean" --githash) == "$expected" ]] || { echo "Expected Lean 4.35.0 ($expected)" >&2; exit 1; }
deps=$(find "$runtime/deps" -mindepth 1 -maxdepth 1 -type d | LC_ALL=C sort | paste -sd: -)
export LEAN_PATH="$runtime/compat:$deps:$install/lean/lib/lean"
export LEAN_NUM_THREADS=2
cd "$root"
"$lean" -j2 Proofs/XuOriginal/XuDualResidual.lean
artifacts=$(mktemp -d)
trap 'rm -rf -- "$artifacts"' EXIT
mkdir -p "$artifacts/Proofs"
"$lean" -j2 -o "$artifacts/Proofs/XuSimpleZeros.olean" Proofs/XuSimpleZeros.lean
LEAN_PATH="$artifacts:$LEAN_PATH" "$lean" -j2 Proofs/DevineSimpleZeros.lean
