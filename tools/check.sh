#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
case "${1:-}" in
  ""|--supporting-only) ;;
  *) echo "usage: sh tools/check.sh [--supporting-only]" >&2; exit 2 ;;
esac
lake build
lake env lean verification/Audit.lean
(cd tools/comparator && lake build comparator lean4export)
ulimit -S -s "$(ulimit -H -s)"
# Upstream's macOS development runner. It does not provide Linux Landrun
# isolation. Statement comparison, axiom checking, and kernel replay still run.
export COMPARATOR_LANDRUN="$PWD/tools/comparator/scripts/fake-landrun.sh"
export COMPARATOR_LEAN4EXPORT="$PWD/tools/lean4export/.lake/build/bin/lean4export"
lake env tools/comparator/.lake/build/bin/comparator verification/comparator.json
lake env tools/comparator/.lake/build/bin/comparator verification/four-chain-comparator.json
if [ "${1:-}" = --supporting-only ]; then
  echo "Supporting results checked; four-projection main theorem NOT checked."
  exit 0
fi
lake env tools/comparator/.lake/build/bin/comparator verification/four-comparator.json
