import SynchronousBinary.Definitions.Tables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace SynchronousBinary

def clockP (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c*c, c*s; c*s, s*s]

def clockQ (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s*s, c*s; c*s, c*c]

theorem clockP_idempotent (c s : ℝ) (h : c*c+s*s=1) :
    clockP c s * clockP c s = clockP c s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockP, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (c*s), congrArg (fun t : ℝ => t*(c*s)) h]

theorem clockQ_idempotent (c s : ℝ) (h : c*c+s*s=1) :
    clockQ c s * clockQ c s = clockQ c s := by
  have he : clockQ c s = clockP s c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [clockP, clockQ, mul_comm]
  rw [he]
  apply clockP_idempotent
  linarith

theorem clock_difference (c s x : ℝ) (hc : c*c=(1+x)/2)
    (hs : s*s=(1-x)/2) :
    clockP c s - clockQ c s = !![x, 0; 0, -x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clockP, clockQ] <;> linarith

theorem clock_sqrt_coefficients (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (Real.sqrt ((1+x)/2))^2 = (1+x)/2 ∧
    (Real.sqrt ((1-x)/2))^2 = (1-x)/2 := by
  constructor <;> apply Real.sq_sqrt <;> linarith

/-- The recurrence identifies the current digit from the normalized level. -/
theorem clock_digit_cutoff (r x y : ℝ) (digit : Bool)
    (hr : 1 < r) (hy : 0 < y) (hy' : y ≤ 1)
    (h : y = 2*x-r*(if digit then 1 else 0)) :
    (digit = true ↔ (1:ℝ)/2 < x) := by
  cases digit <;> simp_all <;> linarith

theorem clock_endpoint_predecessor (r x : ℝ) (digit : Bool)
    (hr : 1 < r) (hx : x ≤ 1)
    (h : 1 = 2*x-r*(if digit then 1 else 0)) : digit = false := by
  cases digit
  · rfl
  · simp only [if_true, mul_one] at h
    linarith

end SynchronousBinary
