#!/usr/bin/env bash
# Michael Devine | mike@circumjovial.com | https://circumjovial.com
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
: "${LEAN_PREFIX:?Set LEAN_PREFIX to the pinned Lean installation}"
: "${LEAN_RUNTIME:?Set LEAN_RUNTIME to the extracted compact runtime}"
lean="$LEAN_PREFIX/bin/lean"
test "$("$lean" --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
deps=$(find "$LEAN_RUNTIME/deps" -mindepth 1 -maxdepth 1 -type d | LC_ALL=C sort | paste -sd: -)
export PATH="$LEAN_PREFIX/bin:$PATH"
export LEAN_PATH="$LEAN_RUNTIME/interface:$LEAN_RUNTIME/compat:$deps:$LEAN_PREFIX/lib/lean"
cd "$proof"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
(cd "$proof/../XuTheorem1" && "$lean" -j2 -o "$build/XuSimpleZeros.olean" XuSimpleZeros.lean)
LEAN_PATH="$build:$LEAN_PATH" "$lean" -j2 DevineSimpleZeros.lean
