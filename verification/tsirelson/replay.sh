#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
ulimit -S -s "$(ulimit -H -s)"
export LEAN_NUM_THREADS=1
(cd tools/comparator && lake build Comparator)
export LEAN_PATH="$PWD/tools/comparator/.lake/build/lib/lean:$PWD/tools/lean4export/.lake/build/lib/lean:${LEAN_PATH:-}"
lake env lean -j1 --run verification/tsirelson/Replay.lean "$@"
