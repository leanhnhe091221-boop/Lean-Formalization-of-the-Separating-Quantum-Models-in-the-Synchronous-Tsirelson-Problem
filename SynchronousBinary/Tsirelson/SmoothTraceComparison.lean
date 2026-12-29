import SynchronousBinary.Tsirelson.SmoothTracePrimitive

/-! Uniform affine replacement in (12.6). Linearizing both tuples at
the same anchor costs o(t²) when the curvature parameter κ tends to zero. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open scoped ComplexOrder
open Filter Topology
set_option maxHeartbeats 1000000

theorem replace_pair {μ β κ c t K : ℝ}
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x)) {X Y R : B}
    (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y) (hr : IsSelfAdjoint R)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    (hr' : spectrum ℝ R ⊆ Interval)
    (hd : ‖τ.toPreGNS (X-R)‖ ≤ K * |t|) (he : ‖τ.toPreGNS (Y-R)‖ ≤ K * |t|) :
    |(τ (cfc (perturbation κ μ β c) X - cfc (perturbation κ μ β c) Y -
      cfc (gradient κ μ β c) R * (X-Y))).re| ≤ 4*|κ| * K^2*t^2 := by
  have aux {A : B} (ha : IsSelfAdjoint A) (ha' : spectrum ℝ A ⊆ Interval)
      (h : ‖τ.toPreGNS (A-R)‖ ≤ K * |t|) :
      |(τ (cfc (perturbation κ μ β c) A - cfc (perturbation κ μ β c) R -
       cfc (gradient κ μ β c) R * (A-R))).re| ≤ 2*|κ| * (K^2*t^2) := by
    have hh := perturbation_remainder hm hb τ ht ha hr ha' hr' κ c
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,sq_abs] at hs
    exact hh.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hp := abs_le.mp (aux hx hx' hd)
  have hq := abs_le.mp (aux hy hy' he)
  rw [abs_le]
  simp only [mul_sub,map_sub,Complex.sub_re] at hp hq ⊢
  constructor <;> linarith only [hp,hq]


theorem replace_small {e κ t : ℕ → ℝ} (K : ℝ) (hk : Tendsto κ atTop (𝓝 0))
    (he : ∀ᶠ a in atTop, |e a| ≤ 4 * |κ a| * K^2 * (t a)^2) :
    Tendsto (fun a => e a / t a ^ 2) atTop (𝓝 0) := by
  have hu : Tendsto (fun a => 4 * |κ a| * K^2) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero,zero_mul] using (hk.abs.const_mul 4).mul_const (K^2)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hu
  filter_upwards [he] with a ha
  by_cases h : t a = 0
  · simp only [h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero,abs_zero]
    positivity
  · rw [abs_div,abs_of_nonneg (sq_nonneg (t a))]
    exact (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr ha

end SynchronousBinary.Tsirelson.SmoothTrace
