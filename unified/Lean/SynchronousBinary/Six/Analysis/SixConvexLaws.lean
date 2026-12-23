import SynchronousBinary.Six.Pencils.SixPencilPolynomial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic

/-! Equality of the second moment upgrades one-sided convex order to equality of
all moments for bounded self-adjoint elements. No spectral measure or regularity
of a distribution function is needed: on both spectra any monomial is a smooth
compactly supported function, and a multiple of `t²` convexifies that function
and its negative on the *whole* real line. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open scoped ContDiff
open Set

private theorem convexify (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ k : ℝ, ConvexOn ℝ univ (fun t => f t + k*t^2) := by
  have h1 := (contDiff_infty_iff_deriv.mp hf).2
  have h2 := (contDiff_infty_iff_deriv.mp h1).2
  obtain ⟨l, hl⟩ := (hc.deriv.deriv.isCompact_range h2.continuous).bddBelow
  refine ⟨-l/2, ?_⟩
  let k := -l/2
  have D (t : ℝ) : HasDerivAt (fun r => f r + k*r^2) (deriv f t + k*(2*t)) t := by
    simpa [Pi.add_def] using ((hf.differentiable (by simp) t).hasDerivAt.add ((hasDerivAt_pow 2 t).const_mul k))
  have DD (t : ℝ) : HasDerivAt (fun r => deriv f r + k*(2*r)) (deriv (deriv f) t + 2*k) t := by
    simpa [Pi.add_def, mul_comm k 2] using ((h1.differentiable (by simp) t).hasDerivAt.add
      (((hasDerivAt_id' t).const_mul 2).const_mul k))
  apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    ((hf.continuous.add (continuous_const.mul (continuous_id.pow 2))).continuousOn)
    (fun t _ => (D t).hasDerivWithinAt) (fun t _ => (DD t).hasDerivWithinAt)
  intro t _
  have := hl (mem_range_self t)
  dsimp [k]
  linarith

variable {A B : Type*} [CStarAlgebra A]
    [CStarAlgebra B]

/-- Order on scalar spectral laws tested by continuous convex functions. -/
def ConvexLawLE (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (x : A) (y : B) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → ConvexOn ℝ univ f → τ (cfc f x) ≤ σ (cfc f y)

theorem ConvexLawLE.second {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {x : A} {y : B}
    (h : ConvexLawLE τ σ x y) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    τ (x^2) ≤ σ (y^2) := by
  simpa only [cfc_pow_id _ _ hx, cfc_pow_id _ _ hy] using
    h (fun t => t^2) (continuous_id.pow _) ((by decide : Even 2).convexOn_pow (𝕜 := ℝ))

private theorem cfc_convexified {D : Type*} [CStarAlgebra D] (f : ℝ → ℝ) (hf : Continuous f) (k : ℝ) (d : D) (hd : IsSelfAdjoint d) :
        cfc (fun t : ℝ => f t + k*t^2) d = cfc f d + k • d^2 := by
      rw [cfc_add (a := d) f (fun t : ℝ => k*t^2) hf.continuousOn
        ((continuous_const.mul (continuous_id.pow 2)).continuousOn),
        cfc_const_mul k (fun t : ℝ => t^2) d, cfc_pow_id d 2 hd]

theorem ConvexLawLE.sameMoments_of_second {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {x : A} {y : B}
    (h : ConvexLawLE τ σ x y) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (h2 : τ (x^2) = σ (y^2)) : SameMoments τ σ x y := by
  have compare (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      τ (cfc f x) ≤ σ (cfc f y) := by
    obtain ⟨k, hk⟩ := convexify f hf hc
    have H := h (fun t => f t + k*t^2) (hf.continuous.add (continuous_const.mul (continuous_id.pow 2))) hk
    rw [cfc_convexified f hf.continuous k x hx, cfc_convexified f hf.continuous k y hy, map_add, map_add, map_smul, map_smul, h2] at H
    exact le_of_add_le_add_right H
  intro n
  let R := max (‖x‖ * ‖(1:A)‖) (‖y‖ * ‖(1:B)‖) + 1
  let b : ContDiffBump (0:ℝ) := ⟨R, R+1, by dsimp [R]; positivity, by linarith⟩
  let f (t : ℝ) := b t * t^n
  have hf : ContDiff ℝ ∞ f := b.contDiff.mul (contDiff_id.pow n)
  have hc : HasCompactSupport f := b.hasCompactSupport.mul_right
  have fx : cfc f x = x^n := by
    rw [← cfc_pow_id (R := ℝ) x n hx]
    apply cfc_congr
    intro s hs
    have bound := spectrum.norm_le_norm_mul_of_mem hs
    have hball : s ∈ Metric.closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact bound.trans ((le_max_left _ _).trans (by dsimp [b, R]; linarith))
    simp [f, b.one_of_mem_closedBall hball]
  have fy : cfc f y = y^n := by
    rw [← cfc_pow_id (R := ℝ) y n hy]
    apply cfc_congr
    intro s hs
    have bound := spectrum.norm_le_norm_mul_of_mem hs
    have hball : s ∈ Metric.closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact bound.trans ((le_max_right _ _).trans (by dsimp [b, R]; linarith))
    simp [f, b.one_of_mem_closedBall hball]
  have hu := compare f hf hc
  have hl := compare (-f) hf.neg hc.neg
  simp only [Pi.neg_def, cfc_neg, map_neg, neg_le_neg_iff, fx, fy] at hu hl
  exact le_antisymm hu hl

end SynchronousBinary.Six
