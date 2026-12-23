import SynchronousBinary.Eight.Words.IntervalWordCyclePartition
import SynchronousBinary.Eight.Clocks.ClockTraceDefinitions

/-! The actual cyclic coordinates and the explicit seventh-projection error. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

abbrev Cycle {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :=
  Fin ((word m S p R).length-1+1)

def cycleLevel {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (i : Cycle S p R) : ℝ := normalizedRead S p R i.val

def cycleReplacementError {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) : ℝ :=
  150*((word m S p R).length:ℝ)^2/(2:ℝ)^(3*R)

def cycleComparisonError {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) : ℝ :=
  2/(257*(1/(2:ℝ)^(7+S.sup id)))*Real.sqrt (cycleReplacementError S p R)

def cycleRemainderConstant {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) : ℝ :=
  2*(Fintype.card (Cycle S p R ⊕ Cycle S p R):ℝ)*
    FiniteSpectral.normalFormBound (ClockTrace.levels 256 (cycleLevel S p R))

end SynchronousBinary.IntervalWord
