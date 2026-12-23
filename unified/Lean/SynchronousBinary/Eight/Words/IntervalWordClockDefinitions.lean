import SynchronousBinary.Eight.Words.IntervalWordCycleDefinitions
import SynchronousBinary.Eight.Clocks.ClockSixMomentDefinitions
import Mathlib.Data.List.GetD

/-! The six scalar clock projections for the actual constructed cyclic word. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

def cycleDigit {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (i : Cycle S p R) : Bool := (word m S p R).getD i.val false

def cycleOrigin {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) : Cycle S p R :=
  ⟨0,Nat.zero_lt_succ _⟩

def cycleClock {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :=
  ClockScalar.allSix (cycleLevel S p R) (finRotate ((word m S p R).length-1+1)).symm
    (cycleDigit S p R) (cycleOrigin S p R)

end SynchronousBinary.IntervalWord
