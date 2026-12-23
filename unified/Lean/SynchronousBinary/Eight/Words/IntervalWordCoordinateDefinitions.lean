import SynchronousBinary.Eight.Words.IntervalWordDistributionDefinitions
import Mathlib.Data.Fintype.Sigma

/-! Local coordinates on the actual intervals of the constructed cyclic word. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

abbrev Position {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :=
  (j : Fin m) × Fin (interval S (p j) R (j.val == 0)).length

abbrev positionLabel {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    Position S p R → Fin m := Sigma.fst

def positionLevel {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (i : Position S p R) : ℝ := normalizedRead S p R (start S p R i.1+i.2.val)

end SynchronousBinary.IntervalWord
