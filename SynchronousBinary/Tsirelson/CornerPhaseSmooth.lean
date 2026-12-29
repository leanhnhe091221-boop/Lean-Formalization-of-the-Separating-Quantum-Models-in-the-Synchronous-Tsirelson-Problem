import SynchronousBinary.Tsirelson.SmoothTraceDerivative
import SynchronousBinary.Tsirelson.CornerPhaseOrbit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §12.2. Lipschitz trace estimates on a spectral interval, in duality
with arbitrary contractions. Smoothing preserves the Lipschitz constant.
Dyadic subdivision eliminates the quadratic error in the smooth case. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open SmoothTrace Filter Topology TracialUltrapower
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

theorem continuous_of_global_lip {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) : Continuous f := by
  have h : LipschitzWith ⟨L,hL⟩ f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact hlip x y
  exact h.continuous

theorem smooth_lipschitz {f : ℝ → ℝ} {L ε : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) (he : 0 < ε) :
    ∃ F G : ℝ → ℝ, (∀ x, |F x - f x| ≤ L*ε) ∧
      (∀ x, HasDerivAt F (G x) x) ∧ (∀ x, |G x| ≤ L) ∧
      (∀ x y, |G x - G y| ≤ (2*L/ε) * |x-y|) := by
  have hf := continuous_of_global_lip hL hlip
  let P (x : ℝ) := ∫ s in (0:ℝ)..x, f s
  have hp (x : ℝ) : HasDerivAt P (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  refine ⟨fun x => (P (x+ε) - P x)/ε, fun x => (f (x+ε) - f x)/ε,?_,?_,?_,?_⟩
  · intro x
    let H (u : ℝ) := P (x+u) - u*f x
    have hH (u : ℝ) : HasDerivAt H (f (x+u) - f x) u := by
      simpa only [H,Function.comp_def,mul_one,one_mul] using!
        (((hp (x+u)).comp u ((hasDerivAt_id' u).const_add x)).sub
          ((hasDerivAt_id' u).mul_const (f x)))
    have h := UniformTaylor.norm_sub_le H _ ε (L*ε) hH (by
      intro u hu
      rw [Real.norm_eq_abs]
      rw [abs_of_pos he] at hu
      exact (hlip _ _).trans (mul_le_mul_of_nonneg_left
        (by rwa [add_sub_cancel_left]) hL))
    simp only [H,add_zero,zero_mul,sub_zero,Real.norm_eq_abs,abs_of_pos he] at h
    rw [div_sub' he.ne',abs_div,abs_of_pos he,div_le_iff₀ he]
    apply le_trans (le_of_eq _) h
    apply congrArg abs;ring
  · intro x
    simpa only [Function.comp_def,mul_one] using!
      (((hp (x+ε)).comp x ((hasDerivAt_id' x).add_const ε)).sub (hp x)).div_const ε
  · intro x
    rw [abs_div,abs_of_pos he,div_le_iff₀ he]
    exact (hlip _ _).trans_eq (by rw [add_sub_cancel_left,abs_of_pos he])
  · intro x y
    rw [←sub_div,abs_div,abs_of_pos he,div_mul_eq_mul_div,
      sub_sub_sub_comm,div_le_div_iff_of_pos_right he]
    apply (abs_sub _ _).trans
    apply (add_le_add (hlip _ _) (hlip _ _)).trans_eq
    rw [add_sub_add_right_eq_sub]
    ring

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a)) (h1 : τ 1 = 1)

private theorem midpoint_range {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval) :
    spectrum ℝ ((1/2:ℝ) • (X+Y)) ⊆ Interval := by
  have hm := (IsSelfAdjoint.all (1/2:ℝ)).smul (hx.add hy)
  have h (v : ℝ) : (1/2:ℝ) • (algebraMap ℝ A v + algebraMap ℝ A v) = algebraMap ℝ A v := by
    module
  intro z hz
  refine ⟨(algebraMap_le_iff_le_spectrum hm).mp ?_ _ hz,
    (le_algebraMap_iff_spectrum_le hm).mp ?_ _ hz⟩
  · rw [← h 0]
    exact smul_le_smul_of_nonneg_left (add_le_add
      ((algebraMap_le_iff_le_spectrum hx).mpr fun _ e => (hx' e).1)
      ((algebraMap_le_iff_le_spectrum hy).mpr fun _ e => (hy' e).1)) (by norm_num)
  · rw [← h 4]
    exact smul_le_smul_of_nonneg_left (add_le_add
      ((le_algebraMap_iff_spectrum_le hx).mpr fun _ e => (hx' e).2)
      ((le_algebraMap_iff_spectrum_le hy).mpr fun _ e => (hy' e).2)) (by norm_num)

omit [StarOrderedRing A] in
private theorem dual_half {X Y : A} {D : ℝ}
    (hD : ∀ R : A, ‖R‖ ≤ 1 → ‖τ ((X-Y)*R)‖ ≤ D)
    {U V : A} (he : U - V = (1/2:ℝ) • (X-Y)) :
    ∀ R : A, ‖R‖ ≤ 1 → ‖τ ((U-V)*R)‖ ≤ D/2 := by
  intro R hR
  rw [he,smul_mul_assoc,←Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [hD R hR]

include cyc in
private theorem smooth_dyadic {f g : ℝ → ℝ} {L σ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, |g x| ≤ L)
    (hgl : ∀ x y, |g x - g y| ≤ σ * |x-y|) (n : ℕ)
    {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    {D : ℝ} (hD : ∀ R : A, ‖R‖ ≤ 1 → ‖τ ((X-Y)*R)‖ ≤ D) :
    |(τ (cfc f X)).re - (τ (cfc f Y)).re| ≤
      L*D + (1/2:ℝ)^n * σ * ‖τ.toPreGNS (X-Y)‖^2 := by
  induction n generalizing X Y D with
  | zero =>
    have gc := continuous_of_global_lip hσ hgl
    have hrem := remainder τ cyc hx hy hx' hy'
      (show ContinuousOn f Interval from fun x _ => (hf x).continuousAt.continuousWithinAt)
      gc.continuousOn (scalar_remainder hσ (fun x _ => hf x) (fun _ _ _ _ => hgl _ _))
    have hp : |(τ (cfc g Y * (X-Y))).re| ≤ L*D := by
      rw [cyc]
      apply (Complex.abs_re_le_norm _).trans
      have hb := gradient_bound hy hy' gc.continuousOn (fun x _ => hg x)
      rcases hL.eq_or_lt with h|h
      · rw [←h,norm_le_zero_iff.mp (hb.trans_eq h.symm),mul_zero,map_zero,norm_zero,zero_mul]
      have hR : ‖L⁻¹ • cfc g Y‖ ≤ 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ h,mul_one]
        exact hb
      have hp := hD _ hR
      rw [mul_smul_comm,←Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by positivity : 0 < L⁻¹),inv_mul_le_iff₀ h] at hp
      exact hp
    simp only [map_sub τ,Complex.sub_re] at hrem
    rw [pow_zero,one_mul,abs_le]
    constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,
      (abs_le.mp hrem).1,(abs_le.mp hrem).2]
  | succ n ih =>
    let M := (1/2:ℝ) • (X+Y)
    have hm : IsSelfAdjoint M := (IsSelfAdjoint.all _).smul (hx.add hy)
    have hm' := midpoint_range hx hy hx' hy'
    have e : X-M = (1/2:ℝ) • (X-Y) := by unfold M;module
    have e' : M-Y = (1/2:ℝ) • (X-Y) := by unfold M;module
    have h := (abs_sub_le _ _ _).trans (add_le_add
      (ih hx hm hx' hm' (dual_half τ hD e)) (ih hm hy hm' hy' (dual_half τ hD e')))
    apply h.trans_eq
    rw [e,e',←Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2),pow_succ]
    ring

include h1 in
private theorem trace_close {f g : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : 0 ≤ C) (h : ∀ x, |f x - g x| ≤ C) {X : A} (_hx : IsSelfAdjoint X) :
    |(τ (cfc f X)).re - (τ (cfc g X)).re| ≤ C := by
  rw [←Complex.sub_re,←map_sub,←cfc_sub f g X hf.continuousOn hg.continuousOn]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_trace_le_traceTwoNorm τ h1 _).trans
  apply (traceTwoNorm_le τ h1 _).trans
  exact norm_cfc_le hc (fun x _ => h x)

include cyc h1 in
theorem tracial_lipschitz_interval {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|)
    {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval)
    {D : ℝ} (hD : ∀ R : A, ‖R‖ ≤ 1 → ‖τ ((X-Y)*R)‖ ≤ D) :
    |(τ (cfc f X)).re - (τ (cfc f Y)).re| ≤ L*D := by
  have hlim : Tendsto (fun ε : ℝ => L*D + 2*L*ε) (𝓝[>] 0) (𝓝 (L*D)) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,add_zero] using ((tendsto_const_nhds (x := L*D)).add (hid.const_mul (2*L)))
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds) hlim
    (eventually_mem_nhdsWithin.mono fun ε (he : 0 < ε) => ?_)
  obtain ⟨F,G,hclose,hf,hg,hgl⟩ := smooth_lipschitz hL hlip he
  have htc {Z : A} (hz : IsSelfAdjoint Z) := trace_close τ h1 (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
    (continuous_of_global_lip hL hlip) (by positivity : 0 ≤ L*ε) hclose hz
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have ha := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := L*D)).add ((hp.mul_const (2*L/ε)).mul_const
      (‖τ.toPreGNS (X-Y)‖^2))) (Eventually.of_forall fun n =>
        smooth_dyadic τ cyc hL (by positivity : 0 ≤ 2*L/ε) hf hg hgl n hx hy hx' hy' hD)
  simp only [zero_mul,add_zero] at ha
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp (htc hx)).1,(abs_le.mp (htc hx)).2,(abs_le.mp (htc hy)).1,(abs_le.mp (htc hy)).2]

end SynchronousBinary.Tsirelson.Response
