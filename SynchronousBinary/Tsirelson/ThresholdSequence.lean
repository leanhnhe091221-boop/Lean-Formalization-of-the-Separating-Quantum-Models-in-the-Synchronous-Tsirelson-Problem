import SynchronousBinary.Tsirelson.ThresholdRectangle
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Simultaneous diagonal selection for (12.4). One may keep μ fixed.
The target can vary with δ continuously, so no replacement estimate is needed. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Threshold
open Filter MeasureTheory
open scoped Topology
variable {ι : Type*} [Fintype ι]

private theorem exists_in_interval {u v : ℝ} (huv : u < v) {P : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Set.Ioo u v), P t) :
    ∃ t ∈ Set.Ioo u v, P t := by
  have h : volume (Set.Ioo u v) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne'
  have : NeZero (volume.restrict (Set.Ioo u v)) :=
    ⟨mt Measure.restrict_eq_zero.mp h⟩
  exact ((ae_restrict_mem measurableSet_Ioo).and hp).exists

theorem ae_sequence {a : ℝ} (ha : 0 < a) {P Q : ℝ → Prop}
    (hp : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 a), P t)
    (hq : ∀ᶠ t in 𝓝[>] 0, Q t) :
    ∃ k : ℕ → ℝ, StrictAnti k ∧ (∀ n, 0 < k n) ∧ Tendsto k atTop (𝓝[>] 0) ∧
      ∀ n, P (k n) ∧ Q (k n) := by
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hq
  let S := {t | 0 < t ∧ P t ∧ Q t}
  have hit (r : ℝ) (hr : 0 < r) : ∃ t ∈ S, t < r := by
    let d := min a (min b r)
    have hd : 0 < d := lt_min ha (lt_min hb hr)
    have he := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo le_rfl (show d ≤ a by exact min_le_left _ _)) hp
    obtain ⟨t, ht, hpt⟩ := exists_in_interval hd he
    have htr := (lt_min_iff.mp (lt_min_iff.mp ht.2).2)
    exact ⟨t, ⟨ht.1, hpt, hs ⟨ht.1, htr.1⟩⟩, htr.2⟩
  have hglb : IsGLB S 0 := by
    refine ⟨fun _ h => h.1.le, ?_⟩
    intro r hr
    by_contra! hn
    obtain ⟨t, ht, he⟩ := hit r hn
    exact he.not_ge (hr ht)
  obtain ⟨t, ht, _⟩ := hit 1 one_pos
  obtain ⟨k, ha', hk, hk', h⟩ := hglb.exists_seq_strictAnti_tendsto_of_notMem
    (fun h => lt_irrefl _ h.1) ⟨t,ht⟩
  exact ⟨k, ha', hk, tendsto_nhdsWithin_iff.mpr ⟨hk', Eventually.of_forall hk⟩, fun n => (h n).2⟩

theorem varying_approximation (k : ℝ) (hk : 0 < k) (a b : ι → ℝ → ℝ)
    (hb : ∀ i, ContinuousAt (b i) 0)
    (P : ℝ → Prop) (hp : ∀ᶠ δ in 𝓝[>] 0, P δ)
    (hd : ∀ y : UnitAddTorus ι, ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ StrictAnti δ ∧
      Tendsto δ atTop (𝓝[>] 0) ∧
      Tendsto (fun n i => ((a i (δ n) / δ n : ℝ) : UnitAddCircle)) atTop (𝓝 y)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < k^2 ∧ P δ ∧
      ∀ i, ∃ m : ℤ, |a i δ / δ - m - k * b i δ| < k^2 := by
  obtain ⟨δ, hδ, _, hlim, hy⟩ := hd (fun i => ((k * b i 0 : ℝ) : UnitAddCircle))
  have hzero := (tendsto_nhdsWithin_iff.mp hlim).1
  have har : ∀ᶠ n in atTop, ∀ i, ∃ m : ℤ, |a i (δ n) / δ n - m - k * b i (δ n)| < k^2 := by
    rw [eventually_all]
    intro i
    have htarget : Tendsto (fun n => ((k * b i (δ n) : ℝ) : UnitAddCircle))
        atTop (𝓝 ((k * b i 0 : ℝ) : UnitAddCircle)) :=
      (AddCircle.continuous_mk' (1:ℝ)).continuousAt.tendsto.comp
        (((hb i).tendsto.comp hzero).const_mul k)
    have h := ((tendsto_pi_nhds.mp hy i).sub htarget).norm
    rw [sub_self, norm_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (sq_pos_of_pos hk))] with n hn
    rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at hn
    exact ⟨round (a i (δ n) / δ n - k * b i (δ n)), by rwa [sub_right_comm]⟩
  obtain ⟨n, hn, hp', he⟩ := ((hzero.eventually (gt_mem_nhds (sq_pos_of_pos hk))).and
    ((hlim.eventually hp).and har)).exists
  exact ⟨δ n, hδ n, hn, hp', he⟩


/-- Common sequence for Lemma 11.4 and formula (12.4). In particular the
auxiliary condition may include the moving critical point error bound. -/
theorem phase_diagonal {u v β z : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hb : 0 < β) (hb' : β ≤ 1/32) (hz : 2 < z)
    (x : ι → ℝ) (hx : ∀ i, x i ≤ 4) (hinj : Function.Injective x)
    (f : ι → ℝ → ℝ → ℝ → ℝ)
    (he : ∀ i μ, μ ∈ Set.Icc u v → f i μ 0 0 = x i)
    (hl : ∀ i μ, μ ∈ Set.Icc u v → AnalyticAt ℝ (fun p : ℝ × ℝ => f i p.1 p.2 0) (μ,0))
    (b : ι → ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ → ℝ → Prop)
    (hdata : ∀ μ ∈ Set.Ioo u v, ∀ᶠ k in 𝓝[>] (0:ℝ),
      (∀ i, DifferentiableAt ℝ (f i μ k) 0) ∧ (∀ i, ContinuousAt (b i μ k) 0) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), P μ k δ) :
    ∃ μ ∈ Set.Ioo u v, ∃ k δ : ℕ → ℝ, StrictAnti k ∧
      (∀ n, 0 < k n) ∧ Tendsto k atTop (𝓝[>] 0) ∧
      ∀ n, 0 < δ n ∧ δ n < (k n)^2 ∧ P μ (k n) (δ n) ∧
        ∀ i, ∃ m : ℤ, |invCurve ((z-1/2)/k n) μ β (f i μ (k n) (δ n)) / δ n -
            m - k n * b i μ (k n) (δ n)| < (k n)^2 := by
  obtain ⟨a,ha,h⟩ := phase_rectangle hu huv hb hb' hz x hx hinj
    (fun i p => f i p.1 p.2 0) he hl
  obtain ⟨μ,hμ,h'⟩ := exists_in_interval huv (Measure.ae_ae_of_ae_prod h)
  obtain ⟨k, hk, hk₀, hlim, hk'⟩ := ae_sequence ha h' (hdata μ hμ)
  have hd (n : ℕ) := varying_approximation _ (hk₀ n)
    (fun i δ => invCurve ((z-1/2)/k n) μ β (f i μ (k n) δ)) (fun i => b i μ (k n))
    (hk' n).2.2.1 _ (hk' n).2.2.2
    ((hk' n).1.2 (fun i => f i μ (k n)) (hk' n).2.1 (fun _ => rfl))
  choose δ hδ using hd
  exact ⟨μ, hμ, k, δ, hk, hk₀, hlim, hδ⟩

end SynchronousBinary.Tsirelson.Threshold
