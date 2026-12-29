import TsirelsonCoreSolution
import Lean.Util.CollectAxioms

/-! Walk the actual elaborated proof dependencies of the five new core statements.
In particular, the positive direction of 5.1 must be independent of separation.
The full axiom walk is performed by Lean, including imported foundational modules. -/
open Lean
set_option maxHeartbeats 0

private def paperModule (env : Environment) (k : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? k | return false
  let m := env.header.moduleNames[idx.toNat]!
  return m == `TsirelsonCoreSolution || m == `TsirelsonCore ||
    (`SynchronousBinary.Tsirelson).isPrefixOf m

private def dependencies (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    unless paperModule env name do continue
    let some info := env.find? name | continue
    todo := info.type.getUsedConstants.toList ++ todo
    if let some e := info.value? (allowOpaque := true) then
      todo := e.getUsedConstants.toList ++ todo
    if let .recInfo r := info then
      for rule in r.rules do todo := rule.rhs.getUsedConstants.toList ++ todo
  return seen

open Lean Elab Command SynchronousBinary.Tsirelson in
run_cmd do
  let env ← getEnv
  let cases : Array (Name × Array Name × Array Name) := #[
    (``TsirelsonCore.theorem_5_1,
      #[``theorem_5_1, ``Five.Ready.compare, ``Word.Shift.DiagonalAt.local_data_affine,
        ``Five.transfer, ``Five.from_factor, ``Five.lower_bound, ``Five.matrix_nonempty],
      #[``not_C, ``not_E_five, ``Five.obstruction, ``Five.cycle]),
    (``TsirelsonCore.corollary_7_2,
      #[``corollary_7_2, ``Binary.rational_bell, ``Binary.penalize, ``Binary.finite_value,
        ``Binary.sync_rule, ``Binary.win_strict], #[]),
    (``TsirelsonCore.proposition_7_5,
      #[``proposition_7_5, ``Binary.affine_residual, ``Binary.round_against,
        ``Binary.extend_strategy, ``Binary.recover_q, ``Binary.recover_qs, ``Binary.recover_qa],
      #[``not_C, ``not_E_five]),
    (``TsirelsonCore.corollary_7_6,
      #[``corollary_7_6, ``Binary.Tilt.impossible, ``Binary.Tilt.Chain.success,
        ``Binary.Slices.no_irrational, ``Binary.FiveFrame.limit_moments, ``Five.obstruction,
        ``proposition_7_5, ``Binary.three_of_split, ``Binary.qs_subset_qa, ``Binary.qa_subset_qc], #[]),
    (``TsirelsonCore.corollary_7_7,
      #[``corollary_7_7, ``corollary_7_6, ``Binary.game_of_separation,
        ``Binary.rational_bell, ``Binary.qa_convex, ``Binary.win_strict], #[])]
  let legal := #[``propext, ``Quot.sound, ``Classical.choice]
  for (target,required,forbidden) in cases do
    let some (.thmInfo _) := env.find? target | throwError "Not a theorem {target}"
    let axioms ← collectAxioms target
    for ax in axioms do
      unless legal.contains ax do throwError "Illegal axiom {ax} in {target}"
    let deps := dependencies env target
    for n in deps do
      unless (env.find? n).isSome do throwError "Unresolved dependency {n} of {target}"
    for n in required do
      unless deps.contains n do throwError "Missing dependency {n} in {target}"
    for n in forbidden do
      if deps.contains n then throwError "Unexpected dependency {n} in {target}"
    logInfo m!"PASS {target}  axioms {axioms}  required {required}  excluded {forbidden}"
  logInfo "PASS v3 proof dependencies and axioms for all five core targets"
