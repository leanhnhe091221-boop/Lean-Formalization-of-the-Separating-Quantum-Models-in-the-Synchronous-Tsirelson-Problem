#!/usr/bin/env bash
# Run from any directory with Bash, Git and elan. Keep the pinned Lake manifest.
set -euo pipefail
cd -- "$(dirname -- "$0")"

usage() {
  cat <<'HELP'
Usage: bash reproduce.sh [quick|core|audit|all]
  quick  Check Theorems 1.1 and 1.2, including the four- and five-question
         conclusions of Theorem 1.1 and both theorems' axiom lists (default).
  core   Compare the 30 core statements and replay their proof modules.
  audit  Check the inventory, imports, axiom lists and v3 dependencies.
  all    Run the audit and replay the core and extended proof modules.
Set SKIP_CACHE=1 to skip the mathlib cache download on a prepared checkout.
HELP
}

if (( $# > 1 )); then usage >&2; exit 2; fi
mode=${1-quick}
case "$mode" in
  quick|core|audit|all) ;;
  -h|--help) usage; exit 0 ;;
  *) usage >&2; exit 2 ;;
esac

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
expected=$(<lean-toolchain)
version=$(lean --version)
printf '%s\n' "$version"
if [[ "$version" != "Lean (version ${expected#leanprover/lean4:v},"* ]]; then
  printf 'Expected %s from lean-toolchain. Check the active elan override.\n' "$expected" >&2
  exit 1
fi
if [[ ${SKIP_CACHE:-0} != 1 ]]; then
  lake exe cache get
fi

v=verification/tsirelson
case "$mode" in
  quick)
    lake build SynchronousBinary.Tsirelson.MainTheorems
    lake env lean --stdin <<'LEAN'
import SynchronousBinary.Tsirelson.MainTheorems
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open SynchronousBinary.Tsirelson
#print Sync
#print Cq
#print Cqa
#print Cqc
#print Dichotomy
#check (theorem_1_1.1 4 (by decide) (by decide) :
  Cq 4 = Cqa 4 ∧ Cqa 4 = Cqc 4)
#check (theorem_1_1.2 5 (by decide) :
  Cq 5 ⊂ Cqa 5 ∧ Cqa 5 ⊂ Cqc 5)
#print PairwiseAmplificationTest
#check theorem_1_2
#print axioms theorem_1_1
#print axioms theorem_1_2

set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``theorem_1_1, ``theorem_1_2] do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "Unapproved axiom {ax} in {name}"
LEAN
    ;;
  core)
    lake build TsirelsonCoreChallenge TsirelsonCoreSolution
    bash "$v/replay.sh" --core
    ;;
  audit) bash "$v/check.sh" --audit-only ;;
  all)   bash "$v/check.sh" --replay ;;
esac
printf 'PASS %s\n' "$mode"
