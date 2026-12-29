import SynchronousBinary.Tsirelson.SmoothTraceDerivative
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.MetricSpace.Thickening

/-! Scalar analytic bounds for the moving critical point in Lemma 12.2.
The constants are fixed by the complex neighborhood of the interval. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open SmoothTrace Metric
open scoped BoundedContinuousFunction
set_option maxHeartbeats 500000

/-- The scaled Taylor series of the real part on a real diameter.
The coefficients are controlled in sup norm by the boundary bound. -/
theorem scaled_taylor_coefficients {f : ℂ → ℂ} {z r C : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball (z:ℂ) r))
    (hb : ∀ u ∈ sphere (z:ℂ) r, ‖f u‖ ≤ C) :
    ∃ a : ℕ →ᵇ ℝ, ‖a‖ ≤ C ∧
      (∀ k : ℕ, a k = (iteratedDeriv k f (z:ℂ)).re * r^k / (k.factorial:ℝ)) ∧
      ∀ t : ℝ, |t-z| < r →
      HasSum (fun k => a k * ((t-z)/r)^k) (f t).re := by
  let a (k : ℕ) := (iteratedDeriv k f (z:ℂ)).re * r^k / (k.factorial:ℝ)
  have ha (k : ℕ) : ‖a k‖ ≤ C := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf hb
    have hd := (Complex.abs_re_le_norm _).trans h
    have hk : 0 < (k.factorial:ℝ) := by positivity
    change ‖_ * _ / _‖ ≤ _
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (pow_pos hr _),abs_of_pos hk,
      div_le_iff₀ hk,mul_comm C]
    exact (le_div_iff₀ (pow_pos hr k)).mp hd
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete a C ha,
    BoundedContinuousFunction.norm_le_of_nonempty.mpr ha,fun _ => rfl,fun t ht => ?_⟩
  have ht' : (t:ℂ) ∈ ball (z:ℂ) r := by
    rwa [mem_ball_iff_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hs := Complex.reCLM.hasSum
    (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn ht')
  refine hs.congr_fun fun k => ?_
  change a k * ((t-z)/r)^k =
    (((k.factorial:ℂ)⁻¹) * (((t:ℂ)-(z:ℂ)) ^ k * iteratedDeriv k f (z:ℂ))).re
  rw [←Complex.ofReal_sub,←Complex.ofReal_pow,←Complex.ofReal_natCast,
    ←Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  unfold a
  rw [div_pow]
  have hk : 0 < (k.factorial:ℝ) := by positivity
  field_simp

/-- A common radius leaves room for two applications of Cauchy's
estimate at every point in the interval. -/
theorem interval_discs {Ω : Set ℂ} (ho : IsOpen Ω) (hΩ : ∀ t ∈ Interval, (t:ℂ) ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Interval, ∀ u ∈ closedBall (t:ℂ) r, closedBall u r ⊆ Ω := by
  let S := Complex.ofReal '' Interval
  have hc : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨d,hd,hs⟩ := hc.exists_cthickening_subset_open ho (Set.image_subset_iff.mpr hΩ)
  refine ⟨d/2,by positivity,fun t ht u hu => ?_⟩
  have h : (t:ℂ) ∈ S := Set.mem_image_of_mem _ ht
  have he : d/2 + dist u (t:ℂ) ≤ d := by
    rw [mem_closedBall] at hu
    linarith
  exact (closedBall_subset_closedBall' he).trans ((closedBall_subset_cthickening h d).trans hs)

/-- Cauchy bounds for the derivative on a whole tube and for the
second derivative on the real interval. -/
theorem derivative_tube {Ω : Set ℂ} {r σ : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (ho : IsOpen Ω)
    (hs : ∀ t ∈ Interval, ∀ u ∈ closedBall (t:ℂ) r, closedBall u r ⊆ Ω)
    (hf : DifferentiableOn ℂ f Ω) (hb : ∀ u ∈ Ω, ‖f u‖ ≤ σ) :
    (∀ t ∈ Interval, ∀ u ∈ closedBall (t:ℂ) r, ‖deriv f u‖ ≤ σ / r) ∧
      ∀ t ∈ Interval, ‖deriv (deriv f) (t:ℂ)‖ ≤ σ / r / r := by
  have hd (t : ℝ) (ht : t ∈ Interval) (u : ℂ) (hu : u ∈ closedBall (t:ℂ) r) :
      ‖deriv f u‖ ≤ σ / r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hf.diffContOnCl_ball (hs t ht u hu))
      (fun v hv => hb v (hs t ht u hu (sphere_subset_closedBall hv)))
  refine ⟨hd,fun t ht => ?_⟩
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((hf.deriv ho).diffContOnCl_ball (hs t ht _ (mem_closedBall_self hr.le)))
    (fun u hu => hd t ht u (sphere_subset_closedBall hu))

/-- One neighborhood and one bound for every center of expansion. -/
theorem cauchy_derivative_bounds (Ω : Set ℂ) (ho : IsOpen Ω)
    (hΩ : ∀ t ∈ Interval, (t:ℂ) ∈ Ω) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ (f : ℂ → ℂ) (σ : ℝ), 0 ≤ σ →
      DifferentiableOn ℂ f Ω → (∀ u ∈ Ω, ‖f u‖ ≤ σ) →
      let F := fun t : ℝ => (f t).re
      let g := fun t : ℝ => (deriv f t).re
      (∀ t ∈ Interval, HasDerivAt F (g t) t) ∧ ContinuousOn g Interval ∧
      (∀ t ∈ Interval, |g t| ≤ K*σ) ∧
      (∀ s ∈ Interval, ∀ t ∈ Interval, |g t - g s| ≤ K*σ*|t-s|) ∧
      ∀ z ∈ Interval, ∃ a : ℕ →ᵇ ℝ, ‖a‖ ≤ K*σ ∧
        (∀ k : ℕ, a k = (iteratedDeriv k (deriv f) (z:ℂ)).re * r^k / (k.factorial:ℝ)) ∧
        ∀ t : ℝ, |t-z| < r →
        HasSum (fun k => a k * ((t-z)/r)^k) (g t) := by
  obtain ⟨r,hr,hs⟩ := interval_discs ho hΩ
  let K := max (1/r) (1/r/r)
  have hK : 0 < K := (one_div_pos.mpr hr).trans_le (le_max_left _ _)
  refine ⟨r,K,hr,hK,fun f σ hσ hf hb => ?_⟩
  obtain ⟨hd,hd'⟩ := derivative_tube hr ho hs hf hb
  have h1 : σ / r ≤ K*σ := by
    rw [show σ / r = (1/r)*σ by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hσ
  have h2 : σ / r / r ≤ K*σ := by
    rw [show σ / r / r = (1/r/r)*σ by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hσ
  have hF (t : ℝ) (ht : t ∈ Interval) :=
    (hf.differentiableAt (ho.mem_nhds (hΩ t ht))).hasDerivAt.real_of_complex
  have hG (t : ℝ) (ht : t ∈ Interval) :=
    ((hf.deriv ho).differentiableAt (ho.mem_nhds (hΩ t ht))).hasDerivAt.real_of_complex
  refine ⟨hF,
    fun t ht => (hG t ht).continuousAt.continuousWithinAt,
    fun t ht => (Complex.abs_re_le_norm _).trans
      ((hd t ht _ (mem_closedBall_self hr.le)).trans h1),?_,?_⟩
  · exact derivative_lipschitz hG (fun t ht =>
      (Complex.abs_re_le_norm _).trans ((hd' t ht).trans h2))
  · intro z hz
    exact scaled_taylor_coefficients hr ((hf.deriv ho).diffContOnCl_ball
      (hs z hz _ (mem_closedBall_self hr.le)))
      (fun u hu => (hd z hz u (sphere_subset_closedBall hu)).trans h1)

theorem cauchy_bounds (Ω : Set ℂ) (ho : IsOpen Ω)
    (hΩ : ∀ t ∈ Interval, (t:ℂ) ∈ Ω) (z : ℝ) (hz : z ∈ Interval) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ (f : ℂ → ℂ) (σ : ℝ), 0 ≤ σ →
      DifferentiableOn ℂ f Ω → (∀ t ∈ Interval, (f t).im = 0) → (∀ u ∈ Ω, ‖f u‖ ≤ σ) →
      let F := fun t : ℝ => (f t).re
      let g := fun t : ℝ => (deriv f t).re
      ContinuousOn F Interval ∧ ContinuousOn g Interval ∧
      (∀ t ∈ Interval, |g t| ≤ K*σ) ∧
      (∀ s ∈ Interval, ∀ t ∈ Interval, |F t - F s - g s * (t-s)| ≤ K*σ*(t-s)^2) ∧
      ∃ a : ℕ →ᵇ ℝ, ‖a‖ ≤ K*σ ∧ ∀ t : ℝ, |t-z| < r →
        HasSum (fun k => a k * ((t-z)/r)^k) (g t) := by
  obtain ⟨r,K,hr,hK,h⟩ := cauchy_derivative_bounds Ω ho hΩ
  refine ⟨r,K,hr,hK,fun f σ hσ hf _ hb => ?_⟩
  obtain ⟨hF,hG,hG',hl,ht⟩ := h f σ hσ hf hb
  obtain ⟨a,ha,_,hs⟩ := ht z hz
  exact ⟨fun t ht => (hF t ht).continuousAt.continuousWithinAt,hG,hG',
    scalar_remainder (mul_nonneg hK.le hσ) hF hl,a,ha,hs⟩

end SynchronousBinary.Tsirelson.GlobalCritical
