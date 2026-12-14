#!/usr/bin/env bash
# Run in a standard Lean/Lake environment. No bundled toolchain or build cache.
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "${1:-all}" in
  -h|--help) echo 'Usage: bash reproduce.sh [all|quick|six|shuffle]'; exit 0;;
  all|quick|six|shuffle) mode=${1:-all};;
  *) echo 'Usage: bash reproduce.sh [all|quick|six|shuffle]' >&2; exit 2;;
esac
[[ $# -le 1 ]] || { echo 'Too many arguments' >&2; exit 2; }
for cmd in lake lean git python3; do command -v "$cmd" >/dev/null || { echo "Missing: $cmd" >&2; exit 1; }; done
# Some ZIP extractors ignore Unix execution bits.
[[ -x tools/comparator/scripts/fake-landrun.sh ]] || chmod u+x tools/comparator/scripts/fake-landrun.sh
log="repro-runs/$(date -u +%Y%m%dT%H%M%SZ)-$mode-$$"; mkdir -p "$log"
run() { local name=$1; shift; printf 'Running %s (log: %s/%s.log)\n' "$name" "$log" "$name"; "$@" 2>&1 | tee "$log/$name.log"; }
run lean-version lean --version
run lake-version lake --version
grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$log/lean-version.log" || { echo 'Expected official Lean 4.33.1 from lean-toolchain.' >&2; exit 1; }
# Lake materializes missing packages using the SHAs already recorded in our manifest.
# Do not run `lake update`, which would re-resolve dependencies.
if [[ $mode == all ]]; then
  run build lake build SynchronousBinary SixChallenge SixSolution
elif [[ $mode == shuffle ]]; then
  run build lake build SynchronousBinary.SixPencilObstruction
elif [[ $mode == quick ]]; then
  run build lake build SynchronousBinary.SixMeasurements
else
  run build lake build SixChallenge SixSolution SynchronousBinary.SixMeasurements
fi
python3 - <<'PY'
from pathlib import Path
import json, subprocess
m=json.loads(Path('lake-manifest.json').read_text())
for p in m['packages']:
    if p['type']!='git': raise SystemExit('Unexpected non-Git dependency: '+p['name'])
    path=Path(m['packagesDir'])/p['name']
    sha=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'], text=True).strip()
    if sha!=p['rev']: raise SystemExit(f"Revision mismatch: {p['name']} {sha} != {p['rev']}")
    subprocess.run(['git','-C',str(path),'diff','--quiet','HEAD','--'],check=True)
    print(p['name'],sha)
PY
if [[ $mode == all ]]; then
  run four-eight-endpoints lake env lean verification/CheckMain.lean
  run original-and-project-audit sh tools/check.sh
fi
if [[ $mode == all || $mode == six ]]; then
  run six-audit-replay-comparator sh tools/check-six.sh --replay --compare
elif [[ $mode == quick ]]; then
  run six-audit lake env lean verification/CheckSix.lean
  run six-final-replay lake env leanchecker --verbose SynchronousBinary.SixQuestionSeparation
fi
if [[ $mode != six ]]; then run shuffle-audit-replay sh tools/check-shuffle.sh --replay; fi
if [[ $mode == all ]]; then run comparator-controls python3 tools/comparator_controls.py; fi
printf 'PASS %s\n' "$mode" | tee "$log/RESULT.txt"
