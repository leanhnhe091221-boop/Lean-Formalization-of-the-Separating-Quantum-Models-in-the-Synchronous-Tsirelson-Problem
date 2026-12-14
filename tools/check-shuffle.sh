#!/bin/sh
# Build the complete shuffle-word supplement in dependency order.
set -eu
cd "$(dirname "$0")/.."
case "$#:${1:-}" in
  0:) replay=false ;;
  1:--replay) replay=true ;;
  *) echo 'usage: sh tools/check-shuffle.sh [--replay]' >&2; exit 2 ;;
esac

# Only imports from the original library and mathlib go through Lake.
lake build SynchronousBinary.SixPencilObstruction SynchronousBinary.TracialWordInput \
  SynchronousBinary.CStarNormLift SynchronousBinary.MatrixPositivePartTrace \
  SynchronousBinary.MatrixOffDiagonalPairing SynchronousBinary.MatrixMomentConvexity \
  SynchronousBinary.FactorDefinitions SynchronousBinary.FactorCorners \
  SynchronousBinary.DiffuseSmallProjections SynchronousBinary.ProjectionPairEndpoints \
  Mathlib.Analysis.Convex.KreinMilman
out=.lake/build/lib/lean
mkdir -p "$out/ShuffleWord"
for mod in ShuffleWord/Gap ShuffleWord/Tracial ShuffleWord/Factor ShuffleWord/Pencil ShuffleWord; do
  printf 'Checking %s.lean\n' "$mod"
  lake env lean -DautoImplicit=false -o "$out/$mod.olean" "$mod.lean"
done
lake env lean -DautoImplicit=false verification/CheckShuffle.lean
if "$replay"; then
  # LeanChecker treats its argument as a module prefix.
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose ShuffleWord
  echo 'PASS: kernel replay of the shuffle-word modules against their imports.'
fi
