#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
(cd tools/comparator && lake build comparator lean4export)
ulimit -S -s "$(ulimit -H -s)"
export COMPARATOR_LEAN4EXPORT="$PWD/tools/lean4export/.lake/build/bin/lean4export"
if [ "$(uname -s)" = Darwin ]; then
  export COMPARATOR_LANDRUN="${COMPARATOR_LANDRUN:-$PWD/tools/comparator/scripts/fake-landrun.sh}"
fi
lake env tools/comparator/.lake/build/bin/comparator "${1:-verification/tsirelson/comparator.json}"
