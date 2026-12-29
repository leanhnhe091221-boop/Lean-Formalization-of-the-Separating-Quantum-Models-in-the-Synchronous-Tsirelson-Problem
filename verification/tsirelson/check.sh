#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
v=verification/tsirelson
case "${1:-}" in
    ""|--audit-only|--core|--v3|--replay) ;;
    *) echo "usage: bash $v/check.sh [--audit-only|--core|--v3|--replay]" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [ -n "${MANUSCRIPT_ZIP:-}" ]; then
    python3 "$v/manuscript.py" "$MANUSCRIPT_ZIP"
fi
case "${1:-}" in
    --core) bash "$v/compare.sh" "$v/core.json"; exit ;;
    --v3)   bash "$v/compare.sh" "$v/v3.json"; exit ;;
esac
lake build TsirelsonCoreChallenge TsirelsonCoreSolution TsirelsonChallenge TsirelsonSolution
index=$(mktemp)
trap 'rm -f "$index"' EXIT
TYPE_INDEX="$index" lake env lean -j1 "$v/Inventory.lean"
python3 "$v/validate.py" "$index"
lake env lean -j1 "$v/Audit.lean"
lake env lean -j1 "$v/V3Audit.lean"
if [ "${1:-}" = --replay ]; then
    bash "$v/replay.sh"
    exit
fi
if [ "${1:-}" = --audit-only ]; then
    echo 'Build and inventory audit complete. Comparator was not requested.'
    exit
fi
bash "$v/compare.sh" "$v/core.json"
bash "$v/compare.sh" "$v/comparator.json"
