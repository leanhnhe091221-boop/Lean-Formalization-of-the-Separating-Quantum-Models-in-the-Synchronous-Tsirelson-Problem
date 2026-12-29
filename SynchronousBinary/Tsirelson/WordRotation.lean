import SynchronousBinary.Tsirelson.WordShiftField
import SynchronousBinary.Tsirelson.RigidField
import SynchronousBinary.Tsirelson.BandHessian
import SynchronousBinary.Tsirelson.WordDiagonal

/-! The contribution of the common rotation to the physical differential (9.9).
All pairings below are bilinear, including on a pair of opposite matrix units. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Response Physical Shift
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

abbrev Gen (n : ℕ) := Fin 4 → Rigid.Mat n →ₗ[ℝ] Rigid.Mat n
abbrev unitAt (i j : Site n) : Rigid.Mat n := Matrix.single i j 1

variable (w : Weights n) (T : Gen n)

def Z (Y : Rigid.Mat n) (i : Fin 4) := bracket (T i Y) (realS w i)

def rho (K X Y : Rigid.Mat n) : ℝ :=
  ∑ i, realW w i * trace (T i (bracket K X) * Z w T Y i)

def raw (a : Parameters) (X Y : Rigid.Mat n) : ℝ :=
  2 * trace (X * a.derivative (realS w) (Z w T Y)) + rho w T (a.eval (realS w)) X Y

structure Rules : Prop where
  zero : ∀ i, T i 1 = 0
  unit : ∀ i : Fin 4, ∀ {a b : Site n}, a ≠ b →
    T i (unitAt a b) = if i.val < 2 then 0 else (w.x a - w.x b)⁻¹ • unitAt a b
  left : ∀ X, trace X = 0 →
    realW w 0 • Z w T X 0 + realW w 1 • Z w T X 1 = Band.chainP X
  lift : ∀ X, trace X = 0 → ∑ i, realW w i • Z w T X i = X

def base : Parameters := ⟨realW w, w.b, 1, -100, 0, 0, 0⟩
def perturb (u v z : ℝ) : Parameters := ⟨realW w, w.b, 0, 0, u, v, z⟩

lemma cycle_trace (A B C : Rigid.Mat n) :
    trace (A * bracket B C) = -trace (bracket A C * B) := by
  rw [bracket, bracket, mul_sub, sub_mul, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc,
    mul_assoc C, trace_mul_comm C, neg_sub]

lemma tr_br (K X : Rigid.Mat n) : trace (bracket K X) = 0 := by
  rw [bracket, trace_sub, trace_mul_comm, sub_self]

lemma rho_swap (K X Y : Rigid.Mat n) :
    rho w T K X Y = - ∑ i, realW w i * trace (Z w T (bracket K X) i * T i Y) := by
  simp only [rho, Z, cycle_trace, mul_neg, Finset.sum_neg_distrib]

lemma trace_at (i j : Site n) (X : Rigid.Mat n) :
    trace (unitAt i j * X) = X j i := by
  simp [unitAt,trace_single_mul]

variable {w T}

lemma right_entry (h : Rules w T) {a b : Site n} (hab : a ≠ b)
    (X : Rigid.Mat n) (hx : trace X = 0) :
    realW w 2 * Z w T X 2 b a + realW w 3 * Z w T X 3 b a = X b a := by
  have e := h.lift X hx
  rw [Fin.sum_univ_four, h.left X hx] at e
  have hh := congrArg (fun Y : Rigid.Mat n => Y b a) e
  simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Band.chainP,
    diagonal_apply_ne _ hab.symm,zero_add] using hh

lemma rho_unit (h : Rules w T) (K X : Rigid.Mat n) {a b : Site n} (hab : a ≠ b) :
    rho w T K X (unitAt a b) =
      -(w.x a - w.x b)⁻¹ * bracket K X b a := by
  rw [rho_swap, Fin.sum_univ_four, ← right_entry h hab _ (tr_br K X)]
  simp only [h.unit _ hab, show (0:Fin 4).val < 2 by decide, show (1:Fin 4).val < 2 by decide,
    show ¬(2:Fin 4).val < 2 by decide, show ¬(3:Fin 4).val < 2 by decide, if_pos, if_false,
    mul_zero, trace_zero, mul_smul_comm, trace_smul, smul_eq_mul, unitAt, trace_mul_single, show MulOpposite.op (1:ℝ) = 1 from rfl, one_smul]
  ring

lemma rho_matched (h : Rules w T) (K : Rigid.Mat n) {a b : Site n} (hab : a ≠ b) :
    rho w T K (unitAt a b) (unitAt b a) = (K a a-K b b)/(w.x a - w.x b) := by
  rw [rho_unit h K _ hab.symm,bracket,Matrix.sub_apply,unitAt,
    Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,← neg_sub (w.x a),
    inv_neg,neg_neg,div_eq_mul_inv]
  ring

lemma diagonal_unit (d : Site n → ℝ) (a b : Site n) :
    bracket (diagonal d) (unitAt a b) = (d a - d b) • unitAt a b := by
  ext i j
  simp only [bracket, Matrix.sub_apply, diagonal_mul, mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    unitAt,single_apply]
  split_ifs with e
  · rw [e.1,e.2,mul_one,one_mul,mul_one]
  · ring

lemma rho_diagonal (h : Rules w T) (d : Site n → ℝ) {a b : Site n} (hab : a ≠ b)
    (Y : Rigid.Mat n) (hy : trace Y = 0) :
    rho w T (diagonal d) (unitAt a b) Y =
      ((d a - d b) / (w.x a - w.x b)) * Y b a := by
  rw [rho, diagonal_unit, Fin.sum_univ_four, ← right_entry h hab Y hy]
  simp only [map_smul,h.unit _ hab,show (0:Fin 4).val < 2 by decide, show (1:Fin 4).val < 2 by decide,
    show ¬(2:Fin 4).val < 2 by decide, show ¬(3:Fin 4).val < 2 by decide, if_pos, if_false,
    smul_zero, zero_mul, trace_zero, smul_mul_assoc, trace_smul, smul_eq_mul, trace_at, div_eq_mul_inv]
  ring

lemma rho_diagonal_right (h : Rules w T) (d : Site n → ℝ) {a b : Site n} (hab : a ≠ b)
    (X : Rigid.Mat n) :
    rho w T (diagonal d) X (unitAt a b) =
      ((d a - d b) / (w.x a - w.x b)) * X b a := by
  rw [rho_unit h _ _ hab,bracket,Matrix.sub_apply,diagonal_mul,mul_diagonal,div_eq_mul_inv]
  ring
