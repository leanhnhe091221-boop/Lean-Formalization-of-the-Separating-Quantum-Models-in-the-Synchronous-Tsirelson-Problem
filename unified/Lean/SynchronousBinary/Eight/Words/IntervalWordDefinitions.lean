import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! The actual finite words used for prescribed interval distributions. The
period blocks are listed in increasing order; only the first interval receives
the shorter distinguishing suffix. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

def period (l : ℕ) : List Bool := true :: List.replicate (l-1) false

def repetitions (p : ℝ) (l R : ℕ) : ℕ := ⌊(R:ℝ)^2*p/(l:ℝ)⌋₊

def body (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) : List Bool :=
  (S.sort (· ≤ ·)).flatMap fun l => (List.replicate (repetitions (p l) l R) (period l)).flatten

def markerPrefix (R : ℕ) : List Bool :=
  [true,true,false] ++ (List.replicate R [true,false,false]).flatten

def suffix (first : Bool) : List Bool :=
  if first then [false,true,false] else [false,false,true,false]

def interval (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool) : List Bool :=
  markerPrefix R ++ suffix first ++ body S p R

def word (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) : List Bool :=
  (List.ofFn fun j : Fin m => interval S (p j) R (j.val == 0)).flatten

end SynchronousBinary.IntervalWord
