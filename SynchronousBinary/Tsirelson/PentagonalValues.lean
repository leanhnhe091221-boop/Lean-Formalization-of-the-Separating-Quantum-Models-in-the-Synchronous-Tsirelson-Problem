import SynchronousBinary.Tsirelson.AppendixBSpectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin

/-! Evaluate the interval expressions of B.3 in the ring of real matrices. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

abbrev Phys := Matrix (Fin 5) (Fin 5) ℝ

variable (u : Inputs)

def readMat (A : Mat) : Phys := Matrix.of fun i j => (A i j).eval u

theorem read_apply (A : Mat) (i j : Fin 5) : readMat u A i j = (A i j).eval u := rfl
theorem eval_zero : Family.eval 0 u = 0 := by
  change (0 : ℤ) / (scale : ℝ) = 0
  simp
theorem eval_one : Family.eval 1 u = 1 := by
  change ((scale : ℤ) : ℝ) / scale = 1
  rw [Int.cast_natCast, div_self (by exact_mod_cast scale_pos.ne')]
theorem eval_rat (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (rat n d hd).eval u = (n:ℝ)/d := rfl
theorem eval_add (x y : Family) : (x + y).eval u = x.eval u + y.eval u := rfl
theorem eval_neg (x : Family) : (-x).eval u = -(x.eval u) := rfl
theorem eval_sub (x y : Family) : (x - y).eval u = x.eval u - y.eval u := rfl
theorem eval_mul (x y : Family) : (x * y).eval u = x.eval u * y.eval u := rfl

theorem read_add (A B : Mat) : readMat u (A+B) = readMat u A + readMat u B := rfl
theorem read_sub (A B : Mat) : readMat u (A-B) = readMat u A - readMat u B := rfl
theorem read_times (x : Family) (A : Mat) :
    readMat u (times x A) = x.eval u • readMat u A := rfl
theorem read_mul (A B : Mat) : readMat u (mul A B) = readMat u A * readMat u B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  simp only [read_apply,mul,eval_add,eval_mul,add_assoc]
theorem read_trace (A : Mat) : (tr A).eval u = (readMat u A).trace := by
  rw [Matrix.trace,Fin.sum_univ_five]
  simp only [Matrix.diag_apply,read_apply,tr,eval_add,add_assoc]
theorem read_bracket (A B : Mat) :
    readMat u (bracket A B) = readMat u A * readMat u B - readMat u B * readMat u A := by
  rw [bracket,read_sub, read_mul, read_mul]

theorem read_diag (x : Fin 5 → Family) :
    readMat u (diag x) = Matrix.diagonal fun i => (x i).eval u := by
  ext i j
  rw [read_apply,diag,Matrix.diagonal_apply]
  split <;> simp [eval_zero]

theorem read_scalar (x : Family) : readMat u (scalar x) = x.eval u • (1 : Phys) := by
  rw [scalar, read_diag, Matrix.smul_one_eq_diagonal]

theorem read_multiplier : readMat u multiplier = realK u := rfl

def order : Fin 5 → Fin 5 := ![0,2,1,4,3]

theorem order_bijective : Function.Bijective order := by
  have h : ∀ i, order (order i) = i := by decide
  exact Function.Involutive.bijective h

def cutFactor (i j : Fin 5) : Phys :=
  if i = j then 1 else (u.t i - u.t j)⁻¹ • (realK u - u.t j • (1 : Phys))

theorem read_factor (i j : Fin 5) : readMat u (factor i j) = cutFactor u i j := by
  by_cases h : i = j
  · simp [factor, cutFactor,h,read_scalar,eval_one]
  simp only [factor,dif_neg h,cutFactor,if_neg h,read_times,read_sub,read_multiplier,read_scalar]
  rfl

def spectral (i : Fin 5) : Phys :=
  let f := cutFactor u i
  (f 0 * f 1) * ((f 2 * f 3) * f 4)

theorem read_E (i : Fin 5) : readMat u (E i) = spectral u (order i) := by
  unfold E spectral order
  simp only [read_mul,read_factor]

theorem read_edge (i : Fin 5) : readMat u (edge i) =
    spectral u (order i) - spectral u (order (i+1)) := by
  rw [edge,read_sub,read_E,read_E]

end SynchronousBinary.Tsirelson.AppendixB
