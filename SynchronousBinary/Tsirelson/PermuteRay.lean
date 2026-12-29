import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Homogeneous parts of an identity which is stable under rational
rescaling. We use the identity on a single ray in reciprocal coordinates. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Polynomial
set_option maxHeartbeats 1500000

variable {J : Type*}

def ray (x : J → ℝ) : MvPolynomial J ℚ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap ℚ ℝ)) (fun j => C (x j) * X)

theorem ray_eval (x : J → ℝ) (P : MvPolynomial J ℚ) (t : ℝ) :
    (ray x P).eval t = MvPolynomial.aeval (fun j => x j * t) P := by
  have he : (evalRingHom t).comp (ray x) =
      (MvPolynomial.aeval (R := ℚ) (fun j => x j * t)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [ray]
    · intro i
      simp [ray]
  exact RingHom.congr_fun he P

theorem ray_coeff (x : J → ℝ) (P : MvPolynomial J ℚ) (n : ℕ) :
    (ray x P).coeff n = MvPolynomial.aeval x (MvPolynomial.homogeneousComponent n P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add,coeff_add,hp,hq,_root_.map_add,_root_.map_add]
  | monomial d a =>
    rw [MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.isHomogeneous_monomial (d := d) a rfl)]
    have he : ray x (MvPolynomial.monomial d a) =
        C (MvPolynomial.aeval x (MvPolynomial.monomial d a)) * X ^ d.degree := by
      rw [ray,MvPolynomial.eval₂Hom_monomial,MvPolynomial.aeval_monomial,
        RingHom.comp_apply,Finsupp.prod,Finsupp.prod,Finsupp.degree_apply]
      simp only [mul_pow,Finset.prod_mul_distrib,← Finset.prod_pow_eq_pow_sum,
        _root_.map_mul,_root_.map_prod,_root_.map_pow,mul_assoc]
    rw [he,coeff_C_mul_X_pow]
    split_ifs <;> rfl

theorem ray_identity (x : J → ℝ) (P Q : MvPolynomial J ℚ)
    (y : ℝ) (d : ℕ)
    (h : ∀ t : ℚ, t ≠ 0 → MvPolynomial.aeval (fun j => x j * (t : ℝ)) P =
      y * MvPolynomial.aeval (fun j => x j * (t : ℝ)) Q * (t : ℝ)^d) :
    ray x P = C y * ray x Q * X ^ d := by
  apply Polynomial.eq_of_infinite_eval_eq
  let r : ℕ → ℝ := fun n => ((n+1 : ℕ) : ℝ)
  have hr : Function.Injective r :=
    fun _ _ he => Nat.succ.inj (Nat.cast_injective he)
  apply (Set.infinite_range_of_injective hr).mono
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_mul,eval_pow,eval_C,eval_X,ray_eval]
  simpa [r] using h ((n+1 : ℕ) : ℚ) (by positivity)

theorem ray_component (x : J → ℝ) (P Q : MvPolynomial J ℚ)
    (y : ℝ) (d : ℕ)
    (h : ∀ t : ℚ, t ≠ 0 → MvPolynomial.aeval (fun j => x j * (t : ℝ)) P =
      y * MvPolynomial.aeval (fun j => x j * (t : ℝ)) Q * (t : ℝ)^d)
    (k : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.homogeneousComponent (k+d) P) =
      y * MvPolynomial.aeval x (MvPolynomial.homogeneousComponent k Q) := by
  rw [← ray_coeff,ray_identity x P Q y d h,coeff_mul_X_pow,coeff_C_mul,ray_coeff]

end SynchronousBinary.Tsirelson.Permute
