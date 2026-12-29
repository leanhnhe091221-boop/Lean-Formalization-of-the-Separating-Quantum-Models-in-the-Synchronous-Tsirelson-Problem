import SynchronousBinary.Tsirelson.ThresholdSequence

/-! §12.2. Two successive frequent filters permit independent restrictions
on the grid size after the curve parameters have already been selected. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter MeasureTheory Topology
set_option maxHeartbeats 1100000

variable {ι : Type*} [Fintype ι] {β z : ℝ}

private theorem good_phase_interval {P : ℝ → Prop}
    (h : ∀ᶠ μ in 𝓝 (1/2 : ℝ), P μ) :
    ∃ v : ℝ, 1/2 < v ∧ v < 1 ∧ ∀ μ ∈ Set.Icc (1/2 : ℝ) v, P μ := by
  obtain ⟨a,ha,hp⟩ := Metric.mem_nhds_iff.mp h
  let b := min (a/2) (1/4)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hb₁ : b ≤ a / 2 := min_le_left _ _
  have hb₂ : b ≤ 1 / 4 := min_le_right _ _
  refine ⟨1/2+b, by linarith, by linarith, ?_⟩
  intro μ hμ
  apply hp
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hμ.1)]
  linarith [hμ.2]

def PhaseClose (z μ β κ δ : ℝ) (s ρ : ι → ℝ) : Prop :=
  ∀ i, ∃ n : ℤ, |invCurve ((z-1/2)/κ) μ β (s i) / δ -
    n - κ / rad μ β (s i) * ρ i| ≤ κ*κ

theorem phase_frequently (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : 2 < z)
    (x ρ : ι → ℝ) (hx : ∀ i, x i ≤ 4) (hinj : Function.Injective x)
    (f : ℝ → ℝ → ℝ → ι → ℝ) (P : ℝ → Prop)
    (h : ∀ᶠ μ in 𝓝 (1/2:ℝ), P μ ∧ (∀ i, f μ 0 0 i = x i) ∧
      (∀ i, AnalyticAt ℝ (fun p : ℝ × ℝ => f p.1 p.2 0 i) (μ,0)) ∧
      ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ i, DifferentiableAt ℝ (fun δ => f μ κ δ i) 0) :
    ∃ μ ∈ Set.Icc (0:ℝ) 1, P μ ∧
      ∃ᶠ κ in 𝓝[>] (0:ℝ), ∃ᶠ δ in 𝓝[>] (0:ℝ), PhaseClose z μ β κ δ (f μ κ δ) ρ := by
  obtain ⟨v,hv,hv',hp⟩ := good_phase_interval h
  obtain ⟨a,ha,hae⟩ := phase_rectangle (by norm_num : (0:ℝ) ≤ 1/2) hv hb.1 hb.2 hz x hx hinj
    (fun i p => f p.1 p.2 0 i) (fun i μ hm => (hp μ hm).2.1 i)
    (fun i μ hm => (hp μ hm).2.2.1 i)
  have hvol : volume (Set.Ioo (1/2:ℝ) v) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hv)).ne'
  let : NeZero (volume.restrict (Set.Ioo (1/2:ℝ) v)) :=
    ⟨mt Measure.restrict_eq_zero.mp hvol⟩
  obtain ⟨μ,hm,hμ⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    (Measure.ae_ae_of_ae_prod hae)).exists
  obtain ⟨hP,h₀,hl,hd⟩ := hp μ (Set.Ioo_subset_Icc_self hm)
  have hm' : μ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hm.1],by linarith [hm.2]⟩
  refine ⟨μ,hm',hP,?_⟩
  have hrad : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ i, rad μ β (f μ κ 0 i) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun κ => f μ κ 0 i) 0 :=
      (hl i).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
    have hr : ContinuousAt (fun κ => rad μ β (f μ κ 0 i)) 0 := by
      unfold rad
      fun_prop
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply hr.eventually_ne
    rw [h₀,rad]
    apply (Real.sqrt_pos.2 _).ne'
    nlinarith [hb.2,mul_le_mul_of_nonneg_left (show x i - μ ≤ 4 by linarith [hx i,hm'.1]) hb.1.le]
  obtain ⟨k,_,hk,ht,hk'⟩ := ae_sequence ha hμ (hd.and hrad)
  intro he
  obtain ⟨j,hj⟩ := (ht.eventually he).exists
  have hno : ∀ᶠ δ in 𝓝[>] (0:ℝ), ¬ PhaseClose z μ β (k j) δ (f μ (k j) δ) ρ :=
    not_frequently.mp hj
  have hb' (i) : ContinuousAt (fun δ => ρ i / rad μ β (f μ (k j) δ i)) 0 := by
    have hc := ((hk' j).2.1 i).continuousAt
    have hcont : ContinuousAt (fun δ => rad μ β (f μ (k j) δ i)) 0 := by
      unfold rad
      fun_prop
    exact continuousAt_const.div hcont ((hk' j).2.2 i)
  obtain ⟨δ,_,_,hbad,heq⟩ := varying_approximation (k j) (hk j)
    (fun i δ => invCurve ((z-1/2)/k j) μ β (f μ (k j) δ i))
    (fun i δ => ρ i / rad μ β (f μ (k j) δ i)) hb' _ hno
    ((hk' j).1.2 (fun i δ => f μ (k j) δ i) (hk' j).2.1 (fun _ => rfl))
  apply hbad
  intro i
  obtain ⟨m,hmi⟩ := heq i
  refine ⟨m,?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc,← sq]
  exact hmi.le

end SynchronousBinary.Tsirelson.Threshold
