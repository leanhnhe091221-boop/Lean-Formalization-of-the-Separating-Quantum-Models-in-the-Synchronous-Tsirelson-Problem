import SynchronousBinary.Tsirelson.GeneralSeries
import SynchronousBinary.Tsirelson.SmoothTraceAnchor

/-! The Banach-valued series evaluates the continuous functional
calculus on an entire neighborhood of the scalar physical anchor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.GlobalCritical.General
open Filter Topology Band Response.Phys
open scoped Matrix.Norms.Frobenius
variable {d : ℕ} {z r : ℝ}

def extraction (n : ℕ) : Coeff →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ n

lemma extraction_le (n : ℕ) (a : Coeff) : ‖extraction n a‖ ≤ ‖a‖ := a.norm_coe_le_norm n

lemma finite_cfc_sum (X : Mat d) (h : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hs : ∀ t ∈ spectrum ℝ X, HasSum (fun k => h k t) (g t)) :
    HasSum (fun k => cfc (h k) X) (cfc g X) := by
  have hu : TendstoUniformlyOn (fun s : Finset ℕ => ∑ k ∈ s, h k) g atTop
      (spectrum ℝ X) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply (eventually_all_finite X.finite_real_spectrum).mpr
    intro t ht
    simp only [Finset.sum_apply,dist_comm (g t)]
    exact Metric.tendsto_nhds.mp (hs t ht) _ hε
  have hl := tendsto_cfc_fun hu (Eventually.of_forall fun _ =>
    X.finite_real_spectrum.continuousOn _)
  simp only [cfc_sum h X _ (fun _ _ => X.finite_real_spectrum.continuousOn _)] at hl
  exact hl

def scale (r : ℝ) (x : V d) : Mat d := r⁻¹ • ((1/2:ℝ) • x.val)

lemma scale_eq (r z : ℝ) (x : V d) :
    cfc (fun t => (t-z)/r) (SmoothTrace.anchor z x) = scale r x := by
  have he : (fun t => (t-z)/r) = (fun t => r⁻¹*(id t-z)) := by
    ext t
    rw [div_eq_inv_mul,id_eq]
  have hs := SmoothTrace.anchor_selfadjoint z x
  rw [he,cfc_const_mul _ _ _ (by fun_prop),cfc_sub id _ _ (by fun_prop) (by fun_prop),
    cfc_id ℝ _ hs,cfc_const _ _ hs,Algebra.algebraMap_eq_smul_one]
  simp only [SmoothTrace.anchor,add_sub_cancel_left,scale]

lemma anchor_near (d : ℕ) (z : ℝ) (hr : 0 < r) :
    ∀ᶠ x : V d in 𝓝 0, ‖scale r x‖ < 1 ∧
      ∀ t ∈ spectrum ℝ (SmoothTrace.anchor z x), |t-z| < r := by
  have h : Continuous (fun x : V d => scale r x) := by unfold scale; fun_prop
  let U := {t : ℝ | |t-z| < r}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hm : spectrum ℝ (z • (1:Mat d)) ⊆ U := by
    intro t ht
    have he : t = z := by
      by_contra hn
      rw [← Algebra.algebraMap_eq_smul_one,spectrum.mem_iff,←map_sub] at ht
      exact ht ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map _)
    simpa [U,he] using hr
  have ht := (upperHemicontinuous_spectrum ℝ (Mat d)).upperHemicontinuousAt
    (z • (1 : Mat d)) U (ho.mem_nhdsSet.mpr hm)
  have hl : Tendsto (SmoothTrace.anchor z : V d → Mat d) (𝓝 0) (𝓝 (z • 1)) := by
    have ha : Continuous (SmoothTrace.anchor z : V d → Mat d) := by unfold SmoothTrace.anchor; fun_prop
    simpa only [SmoothTrace.anchor,Submodule.coe_zero,smul_zero,add_zero] using ha.tendsto 0
  exact ((h.tendsto 0).norm.eventually (gt_mem_nhds (by simp [scale]))).and
    ((hl.eventually ht).mono fun _ h => ho.mem_nhdsSet.mp h)

def Models (r z : ℝ) (a : Coeff) (g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |t-z| < r → HasSum (fun k => a k * ((t-z)/r)^k) (g t)

def spectral (r : ℝ) (a : Coeff) (x : V d) : Mat d :=
  eval extraction (Mat d) a (scale r x)

lemma spectral_cfc (d : ℕ) (z : ℝ) (hr : 0 < r) :
    ∀ᶠ x : V d in 𝓝 0, ∀ (a : Coeff) (g : ℝ → ℝ), Models r z a g →
      spectral r a x = cfc g (SmoothTrace.anchor z x) := by
  filter_upwards [anchor_near d z hr] with x hx
  intro a g hg
  have he := eval_hasSum extraction (Mat d) extraction_le hx.1 a
  have hs := SmoothTrace.anchor_selfadjoint z x
  let f (t : ℝ) := (t-z)/r
  have hm := finite_cfc_sum (SmoothTrace.anchor z x) (fun k t => a k * (f t)^k) g
    (fun t ht => hg t (hx.2 t ht))
  have h (k : ℕ) : cfc (fun t => a k * (f t)^k) (SmoothTrace.anchor z x) =
      (extraction k a) • (scale r x)^k := by
    have hf : Continuous f := by unfold f; fun_prop
    rw [cfc_const_mul _ (fun t => (f t)^k) _ (by fun_prop),cfc_pow f _ _ hf.continuousOn hs]
    unfold f
    rw [scale_eq]
    rfl
  simp only [h] at hm
  exact he.unique hm

lemma spectral_analytic (d : ℕ) (r : ℝ) :
    AnalyticAt ℝ (fun p : Coeff × V d => spectral r p.1 p.2) 0 := by
  have ha : AnalyticAt ℝ (scale r : V d → Mat d) 0 := by
    have he := ((space d).subtypeL.analyticAt (0:V d))
    exact (analyticAt_const (v := r⁻¹)).smul
      ((analyticAt_const (v := (1/2:ℝ))).smul he)
  let p := fun x : Coeff × V d => (x.1,scale r x.2)
  have hp : AnalyticAt ℝ p 0 := by
    refine ((ContinuousLinearMap.fst ℝ Coeff (V d)).analyticAt 0).prod ?_
    exact AnalyticAt.comp (g := scale r) (f := fun x : Coeff × V d => x.2)
      ha ((ContinuousLinearMap.snd ℝ Coeff (V d)).analyticAt 0)
  have hz : p 0 = 0 := by simp [p,scale]
  apply AnalyticAt.comp (f := p) (g := fun q => eval extraction (Mat d) q.1 q.2) _ hp
  rw [hz]
  exact eval_analytic _ _ extraction_le

end SynchronousBinary.Tsirelson.GlobalCritical.General
