import SynchronousBinary.Tsirelson.GeneralCauchy
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Bounded real linear extraction of all scaled Taylor coefficients.
Each coefficient is first defined on the analytic subspace; extending
the scalar functionals separately preserves the common sup norm bound. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open Filter Topology SmoothTrace
open scoped BoundedContinuousFunction
set_option maxHeartbeats 550000

namespace CauchyData

def space (Ω : Set ℂ) : Submodule ℝ (Ω →ᵇ ℂ) where
  carrier := {F | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ ∀ u : Ω, F u = f u.val}
  zero_mem' := ⟨fun _ => 0,differentiableOn_const _,fun _ => rfl⟩
  add_mem' := by
    rintro F G ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f + g,hf.add hg,fun u => ?_⟩
    exact congrArg₂ (· + ·) (ef u) (eg u)
  smul_mem' := by
    rintro c F ⟨f,hf,ef⟩
    exact ⟨c • f,hf.const_smul c,fun u => congrArg (c • ·) (ef u)⟩

variable {Ω : Set ℂ} {z : ℝ}

def representative (F : space Ω) : ℂ → ℂ := Classical.choose F.property

theorem represents (F : space Ω) :
    DifferentiableOn ℂ (representative F) Ω ∧ ∀ u : Ω, F.val u = representative F u.val :=
  Classical.choose_spec F.property

theorem local_agreement (ho : IsOpen Ω) (hz : (z:ℂ) ∈ Ω) {F : space Ω}
    {f : ℂ → ℂ} (he : ∀ u : Ω, F.val u = f u.val) :
    representative F =ᶠ[𝓝 (z:ℂ)] f := by
  filter_upwards [ho.mem_nhds hz] with u hu
  exact ((represents F).2 ⟨u,hu⟩).symm.trans (he ⟨u,hu⟩)

def coeff (ho : IsOpen Ω) (hz : (z:ℂ) ∈ Ω) (r : ℝ) (k : ℕ) : space Ω →ₗ[ℝ] ℝ where
  toFun F := (iteratedDeriv (k+1) (representative F) (z:ℂ)).re * r^k / (k.factorial:ℝ)
  map_add' F G := by
    have h := local_agreement ho hz (F := F + G) (f := representative F + representative G)
      (fun u => congrArg₂ (· + ·) ((represents F).2 u) ((represents G).2 u))
    rw [h.iteratedDeriv_eq,
      iteratedDeriv_add (((represents F).1.analyticOnNhd ho _ hz).contDiffAt)
        (((represents G).1.analyticOnNhd ho _ hz).contDiffAt),Complex.add_re,add_mul,add_div]
  map_smul' c F := by
    have h := local_agreement ho hz (F := c • F) (f := c • representative F)
      (fun u => congrArg (c • ·) ((represents F).2 u))
    rw [h.iteratedDeriv_eq,
      iteratedDeriv_const_smul (((represents F).1.analyticOnNhd ho _ hz).contDiffAt),
      Complex.smul_re,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_assoc,mul_div_assoc]

theorem coeff_eq (ho : IsOpen Ω) (hz : (z:ℂ) ∈ Ω) (r : ℝ) (k : ℕ)
    {F : space Ω} {f : ℂ → ℂ} (he : ∀ u : Ω, F.val u = f u.val) :
    coeff ho hz r k F = (iteratedDeriv k (deriv f) (z:ℂ)).re * r^k / (k.factorial:ℝ) := by
  change (iteratedDeriv (k+1) (representative F) (z:ℂ)).re * r^k / (k.factorial:ℝ) = _
  rw [(local_agreement ho hz he).iteratedDeriv_eq,iteratedDeriv_succ']

theorem extend_coeffs (ho : IsOpen Ω) (hz : (z:ℂ) ∈ Ω) (r K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ k : ℕ, ∀ F : space Ω, ‖coeff ho hz r k F‖ ≤ K * ‖F‖) :
    ∃ T : (Ω →ᵇ ℂ) →L[ℝ] (ℕ →ᵇ ℝ), ‖T‖ ≤ K ∧
      ∀ F : space Ω, ∀ k, T F.val k = coeff ho hz r k F := by
  let C (k : ℕ) := (coeff ho hz r k).mkContinuous K (hb k)
  choose E he hn using fun k => exists_extension_norm_eq (space Ω) (C k)
  have hd (F : Ω →ᵇ ℂ) (k : ℕ) : ‖E k F‖ ≤ K * ‖F‖ := by
    refine ((E k).le_opNorm F).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hn k]
    exact (C k).opNorm_le_bound hK (hb k)
  let T : (Ω →ᵇ ℂ) →ₗ[ℝ] (ℕ →ᵇ ℝ) :=
    { toFun := fun F => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun k => E k F) (K * ‖F‖) (hd F)
      map_add' := fun F G => BoundedContinuousFunction.ext fun k => map_add (E k) F G
      map_smul' := fun c F => BoundedContinuousFunction.ext fun k => map_smul (E k) c F }
  have hT (F) : ‖T F‖ ≤ K * ‖F‖ := BoundedContinuousFunction.norm_le_of_nonempty.mpr (hd F)
  exact ⟨T.mkContinuous K hT,(T.mkContinuous K hT).opNorm_le_bound hK hT,fun F k => he k F⟩

end CauchyData

/-- The same scalar estimates as in `cauchy_bounds`, now with one bounded
linear operator producing the normalized Taylor data of every derivative. -/
theorem cauchy_operator (Ω : Set ℂ) (ho : IsOpen Ω)
    (hΩ : ∀ t ∈ Interval, (t:ℂ) ∈ Ω) (z : ℝ) (hz : z ∈ Interval) :
    ∃ (r K : ℝ) (T : (Ω →ᵇ ℂ) →L[ℝ] (ℕ →ᵇ ℝ)), 0 < r ∧ 0 < K ∧ ‖T‖ ≤ K ∧
      ∀ (f : ℂ → ℂ) (σ : ℝ), 0 ≤ σ →
      DifferentiableOn ℂ f Ω → (∀ t ∈ Interval, (f t).im = 0) → (∀ u ∈ Ω, ‖f u‖ ≤ σ) →
      let F := fun t : ℝ => (f t).re
      let g := fun t : ℝ => (deriv f t).re
      ContinuousOn F Interval ∧ ContinuousOn g Interval ∧
      (∀ t ∈ Interval, |g t| ≤ K*σ) ∧
      (∀ s ∈ Interval, ∀ t ∈ Interval, |F t - F s - g s * (t-s)| ≤ K*σ*(t-s)^2) ∧
      ∀ P : Ω →ᵇ ℂ, (∀ u : Ω, P u = f u.val) → ‖T P‖ ≤ K*σ ∧
        ∀ t : ℝ, |t-z| < r → HasSum (fun k => T P k * ((t-z)/r)^k) (g t) := by
  obtain ⟨r,K,hr,hK,h⟩ := cauchy_derivative_bounds Ω ho hΩ
  have hb (k : ℕ) (P : CauchyData.space Ω) :
      ‖CauchyData.coeff ho (hΩ z hz) r k P‖ ≤ K * ‖P‖ := by
    obtain ⟨hf,he⟩ := CauchyData.represents P
    have hp (u : ℂ) (hu : u ∈ Ω) : ‖CauchyData.representative P u‖ ≤ ‖P‖ := by
      exact (congrArg norm (he ⟨u,hu⟩).symm).trans_le (P.val.norm_coe_le_norm _)
    obtain ⟨a,ha,hc,_⟩ := (h _ _ (norm_nonneg P) hf hp).2.2.2.2 z hz
    rw [CauchyData.coeff_eq ho (hΩ z hz) r k he,←hc k]
    exact (a.norm_coe_le_norm _).trans ha
  obtain ⟨T,hT,he⟩ := CauchyData.extend_coeffs ho (hΩ z hz) r K hK.le hb
  refine ⟨r,K,T,hr,hK,hT,fun f σ hσ hf _ hσf => ?_⟩
  obtain ⟨hF,hG,hG',hl,ht⟩ := h f σ hσ hf hσf
  obtain ⟨a,ha,hc,hs⟩ := ht z hz
  refine ⟨fun t ht => (hF t ht).continuousAt.continuousWithinAt,hG,hG',
    scalar_remainder (mul_nonneg hK.le hσ) hF hl, fun P hP => ?_⟩
  let Q : CauchyData.space Ω := ⟨P,f,hf,hP⟩
  have e : T P = a := by
    apply BoundedContinuousFunction.ext
    intro k
    exact (he Q k).trans ((CauchyData.coeff_eq ho (hΩ z hz) r k (F := Q) hP).trans
      (hc k).symm)
  rw [e]
  exact ⟨ha,hs⟩

end SynchronousBinary.Tsirelson.GlobalCritical
