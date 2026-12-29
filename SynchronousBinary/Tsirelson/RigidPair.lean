import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A weighted pair of symmetries in the spectral basis of their sum.
The fixed point is handled separately, so the inner endpoint can be zero. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix

structure Pair (ι : Type*) where
  u : ℝ
  v : ℝ
  sign : ℝ
  hu : 0 < u
  hv : 0 < v
  unit_sign : sign ^ 2 = 1
  x : ι → ℝ
  flip : ι → ι
  endpt : ι
  inv : Function.Involutive flip
  fixed : ∀ i, flip i = i ↔ i = endpt
  outer : x endpt = u + sign * v
  reflect : ∀ i, i ≠ endpt → x (flip i) = - x i
  inside : ∀ i, i ≠ endpt → |u-v| < |x i| ∧ |x i| < u+v

namespace Pair
variable {ι : Type*} [DecidableEq ι] (p : Pair ι)

def f (i : ι) : ℝ :=
  if i = p.endpt then 1 else (p.x i ^ 2 + p.u ^ 2 - p.v ^ 2) / (2*p.u*p.x i)

def g (i : ι) : ℝ := Real.sqrt (1 - p.f i ^ 2)

def S : Matrix ι ι ℝ := Matrix.of fun i j =>
  (if i = j then p.f i else 0) + (if p.flip i = j then p.g i else 0)

def D : Matrix ι ι ℝ := diagonal p.x

def T : Matrix ι ι ℝ := p.v⁻¹ • (p.D - p.u • p.S)

@[simp] lemma f_endpt : p.f p.endpt = 1 := by simp [f]
@[simp] lemma g_endpt : p.g p.endpt = 0 := by simp [g]
omit [DecidableEq ι] in
@[simp] lemma flip_endpt : p.flip p.endpt = p.endpt := (p.fixed _).mpr rfl

lemma f_flip {i : ι} (hi : i ≠ p.endpt) : p.f (p.flip i) = -p.f i := by
  have hn : p.flip i ≠ p.endpt := by
    intro e
    apply hi
    rw [← p.inv i, e, p.flip_endpt]
  rw [f, f, if_neg hn, if_neg hi, p.reflect i hi]
  simp [div_neg]

@[simp] lemma g_flip (i : ι) : p.g (p.flip i) = p.g i := by
  by_cases e : i = p.endpt
  · simp [e]
  · simp [g, p.f_flip e]

omit [DecidableEq ι] in
lemma interior_ne_zero {i : ι} (hi : i ≠ p.endpt) : p.x i ≠ 0 :=
  abs_pos.mp ((abs_nonneg _).trans_lt (p.inside i hi).1)

lemma interior_sq {i : ι} (hi : i ≠ p.endpt) : 0 < 1 - p.f i ^ 2 := by
  have h := p.inside i hi
  have h₁ : (p.u-p.v)^2 < p.x i ^ 2 := by
    nlinarith [sq_abs (p.u-p.v), sq_abs (p.x i), abs_nonneg (p.u-p.v)]
  have h₂ : p.x i ^ 2 < (p.u+p.v)^2 := by
    nlinarith [sq_abs (p.x i), abs_nonneg (p.x i)]
  have he : 0 < (2*p.u*p.x i)^2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) p.hu.ne') (p.interior_ne_zero hi))
  rw [f, if_neg hi, div_pow, sub_pos, div_lt_iff₀ he]
  nlinarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

lemma g_pos {i : ι} (hi : i ≠ p.endpt) : 0 < p.g i :=
  Real.sqrt_pos.mpr (p.interior_sq hi)

lemma circle (i : ι) : p.f i ^ 2 + p.g i ^ 2 = 1 := by
  by_cases e : i = p.endpt
  · simp [e]
  rw [g, Real.sq_sqrt (p.interior_sq e).le]
  ring

lemma diag_formula (i : ι) : 2*p.u*p.x i*p.f i = p.x i ^ 2 + p.u ^ 2 - p.v ^ 2 := by
  by_cases e : i = p.endpt
  · rw [e,p.f_endpt,p.outer]
    linear_combination -p.v^2 * p.unit_sign
  rw [f,if_neg e,mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) p.hu.ne')
    (p.interior_ne_zero e))]

lemma S_apply (i j : ι) : p.S i j =
    (if i = j then p.f i else 0) + (if p.flip i = j then p.g i else 0) := rfl

@[simp] lemma S_diag (i : ι) : p.S i i = p.f i := by
  by_cases e : i = p.endpt <;> simp [p.S_apply,p.fixed,e]

lemma S_edge {i : ι} (hi : i ≠ p.endpt) : 0 < p.S i (p.flip i) := by
  have e : i ≠ p.flip i := fun h => hi ((p.fixed i).mp h.symm)
  simpa [p.S_apply,e] using p.g_pos hi

lemma S_selfAdjoint : IsSelfAdjoint p.S := by
  ext i j
  rw [Matrix.star_apply,star_trivial]
  by_cases e : i = j
  · rw [e]
  have h : p.flip j = i ↔ p.flip i = j := ⟨fun h => by rw [← h,p.inv j],
    fun h => by rw [← h,p.inv i]⟩
  rw [p.S_apply,p.S_apply,if_neg (Ne.symm e),if_neg e]
  simp only [h]
  split
  · rename_i h
    rw [← h,p.g_flip]
  · rfl

lemma T_selfAdjoint : IsSelfAdjoint p.T := by
  have hd : IsSelfAdjoint p.D := by
    ext i j
    simp only [D, Matrix.star_apply, star_trivial, diagonal_apply]
    by_cases e : i = j
    · simp [e]
    · simp [e,Ne.symm e]
  unfold IsSelfAdjoint T
  rw [star_smul,star_trivial,star_sub,hd.star_eq,star_smul,star_trivial,
    p.S_selfAdjoint.star_eq]

lemma sum_eq : p.u • p.S + p.v • p.T = p.D := by
  rw [T,smul_smul,mul_inv_cancel₀ p.hv.ne',one_smul,add_sub_cancel]

variable [Fintype ι]

lemma S_mul (M : Matrix ι ι ℝ) (i j : ι) :
    (p.S * M) i j = p.f i * M i j + p.g i * M (p.flip i) j := by
  simp [Matrix.mul_apply,p.S_apply,add_mul,ite_mul,Finset.sum_add_distrib]

lemma S_sq : p.S * p.S = 1 := by
  ext i j
  rw [p.S_mul,p.S_apply,p.S_apply,p.inv,p.g_flip,Matrix.one_apply]
  by_cases e : i = p.endpt
  · simp [e]
  rw [p.f_flip e]
  by_cases h : i = j
  · rw [← h]; simp only [if_true,if_neg (mt (p.fixed i).mp e)]
    nlinarith [p.circle i]
  rw [if_neg h]
  split <;> ring

lemma anticomm :
    p.u • (p.D * p.S + p.S * p.D) =
    p.D * p.D + p.u ^ 2 • (1 : Matrix ι ι ℝ) - p.v ^ 2 • (1 : Matrix ι ι ℝ) := by
  ext i j
  simp only [D,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,smul_eq_mul,Matrix.one_apply,Matrix.diagonal_apply]
  by_cases e : i = j
  · rw [← e,p.S_diag]; simp only [if_true]
    nlinarith only [p.diag_formula i]
  rw [if_neg e,p.S_apply,if_neg e]
  split
  · rename_i h
    have hn : i ≠ p.endpt := fun he => e (((p.fixed i).mpr he).symm.trans h)
    rw [← h,p.reflect i hn]
    ring
  · ring

lemma T_sq : p.T * p.T = 1 := by
  have h : (p.D - p.u • p.S) * (p.D - p.u • p.S) =
      p.v ^ 2 • (1 : Matrix ι ι ℝ) := by
    rw [sub_mul,mul_sub,mul_sub,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,p.S_sq]
    calc
      _ = p.D * p.D + p.u ^ 2 • (1 : Matrix ι ι ℝ) - p.u • (p.D * p.S + p.S * p.D) := by module
      _ = _ := by rw [p.anticomm,sub_sub_cancel]
  rw [T,smul_mul_assoc,mul_smul_comm,h,smul_smul,smul_smul,← sq,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ p.hv.ne'),one_smul]

omit [DecidableEq ι] in
lemma trace_fixed (a : ι → ℝ) (h : ∀ i, i ≠ p.endpt → a (p.flip i) = -a i) :
    ∑ i, a i = a p.endpt := by
  have he : ∑ i, a (p.flip i) = ∑ i, a i :=
    Equiv.sum_comp (Function.Involutive.toPerm p.flip p.inv) a
  have ht : ∑ i, (a (p.flip i) + a i) = a p.endpt + a p.endpt := by
    rw [Finset.sum_eq_single p.endpt]
    · rw [p.flip_endpt]
    · intro i _ hi
      rw [h i hi,neg_add_cancel]
    · simp
  rw [Finset.sum_add_distrib,he] at ht
  linarith

lemma S_trace : Matrix.trace p.S = 1 := by
  simp only [Matrix.trace,Matrix.diag_apply,p.S_diag]
  rw [p.trace_fixed p.f (fun _ h => p.f_flip h),p.f_endpt]

lemma T_trace : Matrix.trace p.T = p.sign := by
  have hd : Matrix.trace p.D = p.u + p.sign * p.v := by
    rw [D,Matrix.trace_diagonal,p.trace_fixed p.x p.reflect,p.outer]
  have he := congrArg Matrix.trace p.sum_eq
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,p.S_trace,hd,
    smul_eq_mul,smul_eq_mul] at he
  apply mul_left_cancel₀ p.hv.ne'
  linarith

end Pair
end SynchronousBinary.Tsirelson.Rigid
