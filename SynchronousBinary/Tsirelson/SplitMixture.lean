import SynchronousBinary.Tsirelson.SplitPauli
import Mathlib.Tactic.Module

/-! Rotating the two diagonal blocks into each local Pauli frame. The
mixture moment formula here is valid at every order and every scale. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix

variable {A : Type*} [Ring A] [Algebra ℂ A]

def rotateDiag (x y : ℝ) (b c : A) : Half A :=
  !![b + (x:ℂ) • c, (y:ℂ) • c; (y:ℂ) • c, b - (x:ℂ) • c]

def mid (p q : A) : A := (1/2 : ℂ) • (p+q)
def dif (p q : A) : A := (1/2 : ℂ) • (p-q)

theorem mid_add_dif (p q : A) : mid p q + dif p q = p := by
  unfold mid dif
  module

theorem mid_sub_dif (p q : A) : mid p q - dif p q = q := by
  unfold mid dif
  module

def rotated (x y : ℝ) (p q : A) : Half A := rotateDiag x y (mid p q) (dif p q)

set_option maxHeartbeats 1000000 in
theorem rotateDiag_mul {x y : ℝ} (hn : x^2+y^2=1) (b c d e : A) :
    rotateDiag x y b c * rotateDiag x y d e = rotateDiag x y (b*d+c*e) (b*e+c*d) := by
  have h : (x:ℂ)^2 + (y:ℂ)^2 = 1 := by exact_mod_cast hn
  have hz : (((x:ℂ)^2 + (y:ℂ)^2 - 1) • (c*e)) = 0 := by rw [h,sub_self,zero_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotateDiag,mul_apply,Fin.sum_univ_two,add_mul,mul_add,sub_mul,mul_sub,
      smul_mul_assoc,mul_smul_comm]
  · rw [← add_zero (b*d+c*e + _), ← hz]
    module
  · module
  · module
  · rw [← add_zero (b*d+c*e - _), ← hz]
    module

theorem rotated_mul {x y : ℝ} (hn : x^2+y^2=1) (p q r s : A) :
    rotated x y p q * rotated x y r s = rotated x y (p*r) (q*s) := by
  rw [rotated,rotated,rotated,rotateDiag_mul hn]
  congr 1 <;>
    simp only [mid,dif,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub] <;> module

theorem rotated_pow {x y : ℝ} (hn : x^2+y^2=1) (p q : A) (n : ℕ) :
    (rotated x y p q)^n = rotated x y (p^n) (q^n) := by
  induction n with
  | zero =>
    have h : mid (1 : A) 1 = 1 := by unfold mid; module
    simp only [pow_zero,rotated,h,dif,sub_self,smul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotateDiag,one_apply]
  | succ n ih => rw [pow_succ,ih,rotated_mul hn,pow_succ,pow_succ]

theorem mixture_moments (τ : A →ₗ[ℂ] ℂ) {x y : ℝ} (hn : x^2+y^2=1)
    (p q : A) (n : ℕ) : halfTrace τ ((rotated x y p q)^n) = (τ (p^n) + τ (q^n))/2 := by
  rw [rotated_pow hn]
  simp [halfTrace,rotated,rotateDiag,mid]
  ring

def carrier (s x y : ℝ) : Half A := rotateDiag x y 0 ((s:ℂ) • (1:A))

theorem affine_rotated (s x y t : ℝ) (p q : A) :
    carrier s x y + (t:ℂ) • rotated x y p q =
    rotated x y ((s:ℂ) • (1:A) + (t:ℂ) • p) (-((s:ℂ) • (1:A)) + (t:ℂ) • q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [carrier,rotated,rotateDiag,mid,dif,Matrix.add_apply,Matrix.smul_apply,
      of_apply,cons_val_zero',cons_val_succ'] <;> module

def generator (s : ℝ) (f : A) : Half A :=
  let u := (2*(s:ℂ))⁻¹ • f
  !![0,-u;u,0]

theorem generator_skew [StarRing A] [StarModule ℂ A] (s : ℝ) {f : A}
    (hf : IsSelfAdjoint f) : star (generator s f) = -generator s f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator,star_eq_conjTranspose,star_smul,hf.star_eq]

set_option maxHeartbeats 800000 in
theorem generator_velocity {s : ℝ} (hs : 0 < s) (x y : ℝ) (b c f : A) :
    rotateDiag x y b c + (generator s f * carrier s x y - carrier s x y * generator s f) =
    pauli b ((x:ℂ) • c - (y:ℂ) • f) ((y:ℂ) • c + (x:ℂ) • f) 0 := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have he : f = (2*(s:ℂ)) • ((2*(s:ℂ))⁻¹ • f) :=
    by rw [smul_smul,mul_inv_cancel₀ (mul_ne_zero two_ne_zero hs'),one_smul]
  conv_rhs => rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carrier,rotateDiag,generator,pauli,mul_apply,Fin.sum_univ_two,smul_mul_assoc,
      mul_smul_comm] <;> module

end SynchronousBinary.Tsirelson.Split
