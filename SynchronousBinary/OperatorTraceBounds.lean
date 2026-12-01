import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Tactic.Linarith

/-! Passing Hilbert-space norm estimates to a positive trace on an actual operator subalgebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorTrace
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma square_order_of_norm_bound (R T : H →L[ℂ] H) (c : ℝ)
    (h : ∀ u, ‖R u‖^2 ≤ c*‖T u‖^2) : star R*R ≤ (c:ℂ) • (star T*T) := by
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  constructor
  · change star ((c:ℂ) • (star T*T)-star R*R)=(c:ℂ) • (star T*T)-star R*R
    simp only [star_sub,star_smul,star_mul,star_star,Complex.star_def,Complex.conj_ofReal]
  · intro u
    have he : inner ℂ (((c:ℂ) • (star T*T)-star R*R) u) u=
        ((c*‖T u‖^2-‖R u‖^2:ℝ):ℂ) := by
      simp only [sub_apply,smul_apply,
        mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
        inner_sub_left,inner_smul_left,Complex.conj_ofReal,
        ContinuousLinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K,
        Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow]
      rfl
    rw [he]
    exact_mod_cast (sub_nonneg.mpr (h u))

lemma trace_square_bound (S : StarSubalgebra ℂ (H →L[ℂ] H)) (τ : S →ₚ[ℂ] ℂ)
    (R T : S) (c : ℝ) (h : ∀ u, ‖(R : H →L[ℂ] H) u‖^2 ≤ c*‖(T : H →L[ℂ] H) u‖^2) :
    (τ (star R*R)).re ≤ c*(τ (star T*T)).re := by
  have hs : star R*R ≤ (c:ℂ) • (star T*T) := square_order_of_norm_bound (R : H →L[ℂ] H) T c h
  have ht := τ.monotone hs
  have hr := (Complex.le_def.mp ht).1
  change (τ (star R*R)).re ≤ (τ ((c:ℂ) • (star T*T))).re at hr
  simpa only [map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using hr

lemma trace_square_nonneg (S : StarSubalgebra ℂ (H →L[ℂ] H)) (τ : S →ₚ[ℂ] ℂ) (R : S) :
    0 ≤ (τ (star R*R)).re := by
  have hp : (0:S) ≤ star R*R := star_mul_self_nonneg (R : H →L[ℂ] H)
  exact (Complex.nonneg_iff.mp (τ.map_nonneg hp)).1

end SynchronousBinary.OperatorTrace
