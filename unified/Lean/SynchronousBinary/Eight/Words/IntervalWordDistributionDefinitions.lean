import SynchronousBinary.Eight.Words.IntervalWordPositionDefinitions
import SynchronousBinary.Eight.Compression.BinaryFractionDefinitions
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Actual normalized cyclic readings and empirical interval averages. -/
noncomputable section
namespace SynchronousBinary.IntervalWord
open scoped BigOperators

def normalizedRead {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R i : ℕ) : ℝ :=
  BinaryWord.periodicFraction ((word m S p R).rotate i)/BinaryWord.periodicFraction (word m S p R)

def empirical {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m)
    (f : ℝ → ℝ) : ℝ :=
  (∑ i∈Finset.range (interval S (p j) R (j.val == 0)).length,
    f (normalizedRead S p R (start S p R j+i)))/(interval S (p j) R (j.val == 0)).length

end SynchronousBinary.IntervalWord
