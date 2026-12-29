import SynchronousBinary.Tsirelson.ThresholdFlow
import Mathlib.MeasureTheory.Measure.Prod

/-! Lemma 11.4 on a common strip, with product Lebesgue measure. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*} [Fintype ι]

private theorem common_strip {u v β : ℝ} (hu : 0 ≤ u) (hb : 0 < β) (hb' : β ≤ 1/32)
    (x : ι → ℝ) (hx : ∀ i, x i ≤ 4) (lam : ι → ℝ × ℝ → ℝ)
    (he : ∀ i μ, μ ∈ Set.Icc u v → lam i (μ,0) = x i)
    (hl : ∀ i μ, μ ∈ Set.Icc u v → AnalyticAt ℝ (lam i) (μ,0)) :
    ∃ a > (0:ℝ), ∀ p ∈ Set.Ioo u v ×ˢ Set.Ioo (-a) a, ∀ i,
      AnalyticAt ℝ (lam i) p ∧ 0 < 1-4*β*(lam i p - p.1) := by
  let G : Set (ℝ × ℝ) := {p | ∀ i, AnalyticAt ℝ (lam i) p ∧ 0 < 1-4*β*(lam i p - p.1)}
  have hg : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    change ∀ᶠ q in 𝓝 p, ∀ i, AnalyticAt ℝ (lam i) q ∧ 0 < 1-4*β*(lam i q - q.1)
    rw [eventually_all]
    intro i
    have ha := (hp i).1
    have hc : ContinuousAt (fun q => 1-4*β*(lam i q-q.1)) p := by
      have hh := ha.continuousAt
      fun_prop
    exact ha.eventually_analyticAt.and (hc.eventually (lt_mem_nhds (hp i).2))
  have hsub : Set.Icc u v ×ˢ {(0:ℝ)} ⊆ G := by
    rintro ⟨μ,k⟩ ⟨hμ, hk⟩
    change k = 0 at hk
    subst k
    intro i
    refine ⟨hl i μ hμ, ?_⟩
    rw [he i μ hμ]
    dsimp only
    nlinarith [mul_le_mul_of_nonneg_left (show x i - μ ≤ 4 by linarith [hx i, hμ.1]) hb.le]
  obtain ⟨V,W,_,hw,hv,h₀,hvw⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hg hsub
  obtain ⟨a,ha,hw'⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (h₀ (Set.mem_singleton 0)))
  refine ⟨a, ha, ?_⟩
  intro p hp
  apply hvw
  refine ⟨hv (Set.Ioo_subset_Icc_self hp.1), hw' ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact hp.2

private theorem product_independence {U V : Set ℝ} (hu : IsOpen U) (hv : IsOpen V)
    (f : ι → ℝ × ℝ → ℝ)
    (hc : ∀ p ∈ U ×ˢ V, ∀ i, ContinuousAt (f i) p)
    (hae : ∀ᵐ μ ∂volume.restrict U, ∀ᵐ k ∂volume.restrict V, noRelation (fun i => f i (μ,k))) :
    ∀ᵐ p ∂(volume.restrict U).prod (volume.restrict V),
      p ∈ U ×ˢ V ∧ noRelation (fun i => f i p) := by
  classical
  let W := U ×ˢ V
  let S := fun (b : ι → ℤ) => {p | p ∈ W ∧ (b ≠ 0 → (∑ i, (b i : ℝ) * f i p) ≠ 0)}
  have hs (b : ι → ℤ) : IsOpen (S b) := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hw : ∀ᶠ q in 𝓝 p, q ∈ W := (hu.prod hv).mem_nhds hp.1
    by_cases hb : b = 0
    · exact hw.mono fun _ h => ⟨h, fun h' => (h' hb).elim⟩
    have he : ContinuousAt (fun q => ∑ i, (b i:ℝ) * f i q) p := by
      have h := hc p hp.1
      fun_prop
    exact (hw.and (he.eventually_ne (hp.2 hb))).mono fun _ h => ⟨h.1, fun _ => h.2⟩
  have heq : {p | p ∈ W ∧ noRelation (fun i => f i p)} = ⋂ b, S b := by
    ext p
    simp only [S, noRelation, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h b => ⟨h.1, h.2 b⟩, fun h => ⟨(h 0).1, fun b => (h b).2⟩⟩
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · rw [show U ×ˢ V = W from rfl, heq]
    exact MeasurableSet.iInter (fun b => (hs b).measurableSet)
  · filter_upwards [hae, ae_restrict_mem hu.measurableSet] with μ hm hμ
    filter_upwards [hm, ae_restrict_mem hv.measurableSet] with k hk hk'
    exact ⟨⟨hμ, hk'⟩, hk⟩

/-- Lemma 11.4. On any compact μ interval inside the common analytic
domain choose a single sufficiently small κ range. For product-almost
every pair (μ,κ) all integer relations are excluded, and *every*
differentiable variation permits arbitrary target phases. -/
theorem phase_rectangle {u v β z : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hb : 0 < β) (hb' : β ≤ 1/32) (hz : 2 < z)
    (x : ι → ℝ) (hx : ∀ i, x i ≤ 4) (hinj : Function.Injective x)
    (lam : ι → ℝ × ℝ → ℝ)
    (he : ∀ i μ, μ ∈ Set.Icc u v → lam i (μ,0) = x i)
    (hl : ∀ i μ, μ ∈ Set.Icc u v → AnalyticAt ℝ (lam i) (μ,0)) :
    ∃ a > (0:ℝ), ∀ᵐ p ∂(volume.restrict (Set.Ioo u v)).prod (volume.restrict (Set.Ioo 0 a)),
      let U := (z-1/2)/p.2
      noRelation (fun i => invCurve U p.1 β (lam i p)) ∧
        ∀ (f : ι → ℝ → ℝ), (∀ i, DifferentiableAt ℝ (f i) 0) → (∀ i, f i 0 = lam i p) →
        ∀ y : UnitAddTorus ι,
          ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ StrictAnti δ ∧ Tendsto δ atTop (𝓝[>] 0) ∧
            Tendsto (fun n i => ((invCurve U p.1 β (f i (δ n)) / δ n : ℝ) : UnitAddCircle))
              atTop (𝓝 y) := by
  obtain ⟨a, ha, hs⟩ := common_strip hu hb hb' x hx lam he hl
  have he' (i : ι) (μ : ℝ) (hμ : μ ∈ Set.Ioo u v) := he i μ (Set.Ioo_subset_Icc_self hμ)
  have han (i : ι) (μ : ℝ) (hμ : μ ∈ Set.Ioo u v) :
      AnalyticOnNhd ℝ (fun k => lam i (μ,k)) (Set.Ioo (-a) a) := by
    intro k hk
    exact (hs (μ,k) ⟨hμ, hk⟩ i).1.comp (analyticAt_const.prod analyticAt_id)
  have hp (i : ι) (μ : ℝ) (hμ : μ ∈ Set.Ioo u v) (k : ℝ) (hk : k ∈ Set.Ioo (-a) a) :=
    (hs (μ,k) ⟨hμ,hk⟩ i).2
  have h := phase_independence ha (show z-1/2 ≠ 0 by linarith) hb isOpen_Ioo
    (Set.nonempty_Ioo.mpr huv) isPreconnected_Ioo x hinj (fun i μ k => lam i (μ,k)) he' han hp
  let F := fun i (p : ℝ × ℝ) => invCurve ((z-1/2)/p.2) p.1 β (lam i p)
  have hsub : Set.Ioo (0:ℝ) a ⊆ Set.Ioo (-a) a := Set.Ioo_subset_Ioo (by linarith) le_rfl
  have hc (p : ℝ × ℝ) (h₁ : p ∈ Set.Ioo u v ×ˢ Set.Ioo (0:ℝ) a) (i : ι) :
      ContinuousAt (F i) p := by
    have hl' := (hs p ⟨h₁.1, hsub h₁.2⟩ i).1.continuousAt
    have hne : p.2 ≠ 0 := h₁.2.1.ne'
    unfold F invCurve rad
    fun_prop
  refine ⟨a, ha, ?_⟩
  filter_upwards [product_independence isOpen_Ioo isOpen_Ioo F hc h] with p hₚ
  refine ⟨hₚ.2, ?_⟩
  intro f hf heq y
  refine phase_sequencing f hf ?_ ?_ y
  · intro i
    rw [heq]
    exact (hs p ⟨hₚ.1.1, hsub hₚ.1.2⟩ i).2
  · simp only [heq]
    exact hₚ.2

end SynchronousBinary.Tsirelson.Threshold
