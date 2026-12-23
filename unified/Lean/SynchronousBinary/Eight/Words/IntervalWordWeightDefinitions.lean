import SynchronousBinary.Eight.Words.IntervalWordMeasureDefinitions
import Mathlib.Data.Finset.Lattice.Fold

/-! The actual normalization, rational kernel coefficient and largest error
over all ordered pairs of intervals in Proposition word. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

def intervalNormalization {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) : ℝ :=
  empiricalFunctional S p R j (fun x => 1+rho x)

def intervalWeight {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (i j : Fin m) : ℝ :=
  PeriodicKernel.kernelForm (empiricalFunctional S p R i) (empiricalFunctional S p R j)/
    (intervalNormalization S p R i*intervalNormalization S p R j)

def maxWeightError {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (Q : Fin m → Fin m → ℝ) (c₀ α : ℝ) (R : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin m × Fin m)).sup'
    ⟨(⟨0,hm⟩,⟨0,hm⟩),Finset.mem_univ _⟩
    (fun ij => |intervalWeight S p R ij.1 ij.2-(c₀+α*Q ij.1 ij.2)|)

end SynchronousBinary.IntervalWord
