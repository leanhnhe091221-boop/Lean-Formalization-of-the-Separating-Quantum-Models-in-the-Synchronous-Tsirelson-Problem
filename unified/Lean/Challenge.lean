import SynchronousBinary.Definitions.Correlations
import SynchronousBinary.Definitions.ShuffleWord

/-!
# Challenge

The four statements use only definitions. Each placeholder is intentional.
Lean must reject this file until all four have been replaced by proofs.
Build Solution to check the completed results.
-/
set_option warningAsError true

namespace SynchronousBinary.Main

theorem four_binary_equality :
    (Cqcˢ 4 = Cqaˢ 4) ∧ (Cqaˢ 4 = Cqˢ 4) :=
  by sorry

theorem eight_binary_separation :
    Cqaˢ 8 ⊂ Cqcˢ 8 :=
  by sorry

theorem six_binary_separation :
    Cqaˢ 6 ⊂ Cqcˢ 6 :=
  by sorry

theorem shuffle_word_counterexample :
    ¬ Six.SelfAdjointShuffleConjecture :=
  by sorry

end SynchronousBinary.Main
