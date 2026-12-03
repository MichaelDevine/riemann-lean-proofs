#!/usr/bin/env bash
# Michael Devine | mike@circumjovial.com | https://circumjovial.com
# Run with Lean and the matching Mathlib already on the search path.
set -euo pipefail
cd "$(dirname "$0")"
output=${1:-.m20-build}
mkdir -p "$output"
output=$(cd "$output" && pwd)
export LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}"
modules=(
  ZenodoM20Data ZenodoM20Sums ZenodoM20Forms ZenodoM20Gram
  ZenodoM20Pointwise ZenodoM20Moments ZenodoM20Integrals ZenodoM20LocalData ZenodoM20Local
  ZenodoM20ImagData ZenodoM20Imag ZenodoM20GlobalData ZenodoM20Global
  ZenodoM20Certificate
)
for module in "${modules[@]}"; do
  lean -j 1 -o "$output/$module.olean" "$module.lean"
  echo "Verified $module"
done
