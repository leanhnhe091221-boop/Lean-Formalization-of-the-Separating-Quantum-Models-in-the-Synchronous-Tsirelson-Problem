import SynchronousBinary.Tsirelson.SmoothTraceRemainder
import Mathlib.Analysis.Calculus.MeanValue

/-! Scalar derivative hypotheses sufficient for the two-norm estimate. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open scoped ComplexOrder
open Set
variable {f g h : ℝ → ℝ} {σ : ℝ}

theorem scalar_remainder (hσ : 0 ≤ σ)
    (hf : ∀ t ∈ Interval, HasDerivAt f (g t) t)
    (hg : ∀ s ∈ Interval, ∀ t ∈ Interval, |g t - g s| ≤ σ * |t-s|) :
    ∀ s ∈ Interval, ∀ t ∈ Interval, |f t - f s - g s * (t-s)| ≤ σ * (t-s)^2 := by
  intro s hs t ht
  let F (x : ℝ) := f x - g s * x
  have hd (x : ℝ) (hx : x ∈ uIcc s t) :
      HasDerivWithinAt F (g x-g s) (uIcc s t) x := by
    have hf' := hf x (uIcc_subset_Icc hs ht hx)
    simpa only [F,mul_one] using! (hf'.sub ((hasDerivAt_id' x).const_mul (g s))).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ uIcc s t) : ‖g x - g s‖ ≤ σ * |t-s| := by
    rw [Real.norm_eq_abs]
    exact (hg s hs x (uIcc_subset_Icc hs ht hx)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc left_mem_uIcc hx)) hσ)
  have h := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,←sq,sq_abs,
    show F t - F s = f t - f s - g s * (t-s) by unfold F;ring] at h
  exact h

theorem derivative_lipschitz
    (hg : ∀ t ∈ Interval, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Interval, |h t| ≤ σ) :
    ∀ s ∈ Interval, ∀ t ∈ Interval, |g t - g s| ≤ σ * |t-s| := by
  intro s hs t ht
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) 4).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg x hx).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hh x hx) hs ht

theorem derivative_remainder {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x)) {X Y : B}
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    (hf : ∀ t ∈ Interval, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Interval, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Interval, |h t| ≤ σ) :
    |(τ (cfc f X - cfc f Y - cfc g Y * (X-Y))).re| ≤ σ * ‖τ.toPreGNS (X-Y)‖^2 :=
  remainder τ ht hx hy hx' hy'
    (fun x h => (hf x h).continuousAt.continuousWithinAt)
    (fun x h => (hg x h).continuousAt.continuousWithinAt)
    (scalar_remainder ((abs_nonneg _).trans (hh 0 (by norm_num [Interval]))) hf
      (derivative_lipschitz hg hh))

end SynchronousBinary.Tsirelson.SmoothTrace
