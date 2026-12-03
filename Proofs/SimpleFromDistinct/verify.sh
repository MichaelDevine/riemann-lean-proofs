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
objects=$(realpath "${1:?supply the verified DistinctDirect replay build directory}")
test -f "$objects/FrontierDistinctFinal5.olean"
export LEAN_PATH="$objects:$LEAN_PATH"
exec "$lean" -j2 SimpleFromDistinct.lean
