import SynchronousBinary.Tsirelson.SmoothTraceKlein

/-! Uniform second-order trace remainders in the Hilbert norm induced by
a positive trace. The input difference can be large in operator norm. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open scoped ComplexOrder
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x)) {X Y : B}

lemma gnssq (Z : B) : ‖τ.toPreGNS Z‖^2 = realTr τ (star Z*Z) := by
  simpa only [realTr,LinearMap.coe_mk,AddHom.coe_mk,Complex.ofReal_re,←Complex.ofReal_pow,
    PositiveLinearMap.ofPreGNS_toPreGNS] using
    congrArg Complex.re (τ.preGNS_norm_sq (τ.toPreGNS Z))

include ht in
lemma lower (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    (f g : Fn) {σ : ℝ}
    (h : ∀ s t : Interval, -(f t - f s - g s * (t.val-s.val)) ≤ σ * (t.val-s.val)^2) :
    -(realTr τ (ev hx hx' f - ev hy hy' f - ev hy hy' g * (X-Y))) ≤
      σ * ‖τ.toPreGNS (X-Y)‖^2 := by
  let F := f + σ • (coord * coord)
  let G := g + (2*σ) • coord
  have hs (s t : Interval) : (F-G*coord) s + G s * t.val ≤ F t := by
    change f s + σ * (s.val * s.val) - (g s + 2*σ*s.val) * s.val +
      (g s + 2*σ*s.val) * t.val ≤ f t + σ * (t.val*t.val)
    linarith only [h s t]
  have hc := klein τ ht hx hy hx' hy' _ _ _ hs
  have htr : realTr τ (X*Y) = realTr τ (Y*X) := congrArg Complex.re (ht _ _)
  rw [gnssq,star_sub,hx.star_eq,hy.star_eq]
  simp only [F,G,map_sub,map_add,map_smul,map_mul,ev_coord,sub_mul,mul_sub,
    add_mul,smul_mul_assoc,smul_eq_mul,htr] at hc ⊢
  linarith only [hc]

include ht in
theorem remainder (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    {f g : ℝ → ℝ} {σ : ℝ} (hf : ContinuousOn f Interval) (hg : ContinuousOn g Interval)
    (h : ∀ s ∈ Interval, ∀ t ∈ Interval, |f t - f s - g s * (t-s)| ≤ σ * (t-s)^2) :
    |(τ (cfc f X - cfc f Y - cfc g Y * (X-Y))).re| ≤ σ * ‖τ.toPreGNS (X-Y)‖^2 := by
  have h₁ := lower τ ht hx hy hx' hy' (restricted hf) (restricted hg) (σ := σ)
    (fun s t => neg_le.mp (abs_le.mp (h _ s.property _ t.property)).1)
  have h₂ := lower τ ht hx hy hx' hy' (-(restricted hf)) (-(restricted hg)) (σ := σ)
    (by
      intro s t
      change -(-f t.val - -f s.val - -g s.val * (t.val-s.val)) ≤ _
      linarith only [(abs_le.mp (h _ s.property _ t.property)).2])
  change |realTr τ _| ≤ _
  simp only [map_neg,ev_apply,neg_mul,map_sub] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end SynchronousBinary.Tsirelson.SmoothTrace
