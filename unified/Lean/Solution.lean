import SynchronousBinary.Definitions.Correlations
import SynchronousBinary.Definitions.ShuffleWord
import SynchronousBinary.Four.Exact.RealizationTheorem
import SynchronousBinary.Eight.EightQuestionSeparation
import SynchronousBinary.Six.SixQuestionSeparation
import SynchronousBinary.ShuffleWord.Counterexample
import SynchronousBinary.Internal.Supplements
import Lean.Util.CollectAxioms

/-!
# Solution

The statements match Challenge.lean. Each proof uses the corresponding
library theorem with the original physical models. The audit below also
covers supporting modules outside the four shortest dependency paths.
-/
set_option warningAsError true

namespace SynchronousBinary.Main

theorem four_binary_equality :
    (Cqcˢ 4 = Cqaˢ 4) ∧ (Cqaˢ 4 = Cqˢ 4) :=
  QuantumCorrelations.four_question_synchronous_quantum_exact

theorem eight_binary_separation :
    Cqaˢ 8 ⊂ Cqcˢ 8 :=
  QuantumCorrelations.eight_question_synchronous_quantum_strict_subset

theorem six_binary_separation :
    Cqaˢ 6 ⊂ Cqcˢ 6 :=
  QuantumCorrelations.six_question_synchronous_quantum_strict_subset

theorem shuffle_word_counterexample :
    ¬ Six.SelfAdjointShuffleConjecture :=
  Six.not_selfAdjointShuffleConjecture

end SynchronousBinary.Main

-- Audit the four results and every imported project declaration, including
-- private declarations. Module ownership is independent of namespace spelling.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let checkDeps := fun (name : Name) => do
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "Forbidden axiom {ax} in {name}"
  let results := #[
    ``SynchronousBinary.Main.four_binary_equality,
    ``SynchronousBinary.Main.eight_binary_separation,
    ``SynchronousBinary.Main.six_binary_separation,
    ``SynchronousBinary.Main.shuffle_word_counterexample]
  for name in results do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Missing theorem {name}"
    checkDeps name
    logInfo m!"PASS {name} depends on {← collectAxioms name}"
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Challenge then
      throwError "Solution must be independent of Challenge"
    if (`SynchronousBinary).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throwError "Project axiom {ci.name} in {mod}"
        checkDeps ci.name
        declarations := declarations + 1
  unless modules > 0 ∧ declarations > 0 do
    throwError "Empty proof library"
  logInfo m!"PASS {results.size} results and {declarations} declarations in {modules} library modules"
