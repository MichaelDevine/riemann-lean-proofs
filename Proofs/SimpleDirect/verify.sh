#!/usr/bin/env bash
# Michael Devine | mike@circumjovial.com | https://circumjovial.com
set -euo pipefail
proof=$(cd "$(dirname "$0")" && pwd)
replay=$(realpath -m "${1:?supply a writable replay directory}")
shift
python3 "$proof/prepare.py" "$replay"
exec python3 "$proof/build_modules.py" "$replay" "$@"
