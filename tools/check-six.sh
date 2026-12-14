#!/bin/sh
# No new axioms or holes, including in the six-question comparison interface.
set -eu
cd "$(dirname "$0")/.."
replay=false
compare=false
for arg do
  case "$arg" in
    --replay) replay=true ;;
    --compare) compare=true ;;
    *) echo 'usage: sh tools/check-six.sh [--replay] [--compare]' >&2; exit 2 ;;
  esac
done
lake build SynchronousBinary.SixMeasurements
lake env lean verification/CheckSix.lean
if "$replay"; then
  for file in SynchronousBinary/Six*.lean; do
    base=${file##*/}; mod=SynchronousBinary.${base%.lean}
    printf 'Replaying %s\n' "$mod"
    lake env leanchecker "$mod"
  done
  printf 'PASS: kernel replay of all six-question modules against their imports.\n'
fi
if "$compare"; then
  (cd tools/comparator && lake build comparator lean4export)
  ulimit -S -s "$(ulimit -H -s)"
  # Same development runner and replay kernel as the original release.
  export COMPARATOR_LANDRUN="$PWD/tools/comparator/scripts/fake-landrun.sh"
  export COMPARATOR_LEAN4EXPORT="$PWD/tools/lean4export/.lake/build/bin/lean4export"
  lake env tools/comparator/.lake/build/bin/comparator verification/six-comparator.json
fi
