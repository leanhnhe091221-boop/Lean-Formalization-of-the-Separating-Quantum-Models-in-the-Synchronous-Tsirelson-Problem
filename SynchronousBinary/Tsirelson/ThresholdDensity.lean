import SynchronousBinary.Tsirelson.ThresholdSigns
/-! Inverse gap charts are dense on a neighborhood of the equal-weight field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open AppendixA Matrix Rigid
open scoped Matrix.Norms.L2Operator Classical
variable {n : ℕ} {x : GapVector} {j : Fin 8 → ℕ} {p : Weights n}
  {r : GapVector → Site n → ℝ} {V : GapVector → Rigid.Mat n}

abbrev RealChart (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n)
    (f : Option (Fin 8) → Site n) (x : GapVector) :=
  InverseChart r f (arrayM (physicalWeights n) V f) (arrayR (physicalWeights n) V f) x

theorem charts_near_center :
    ∀ᶠ n : ℕ in atTop, ∀ {j : Fin 8 → ℕ} (hj : Legal (Threshold.Physical.dim n) j),
      ∃ (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n),
        AnalyticAt ℝ r center ∧ r center = diagRoots (extended n center) ∧ V center = 1 ∧
        AnalyticAt ℝ V center ∧ ∀ᶠ a in 𝓝 center, ∃ᶠ x in 𝓝 a,
          AlgebraicIndependent ℚ x ∧ FullRank r x ∧ (∀ᶠ y in 𝓝 x, FrameAt r V y) ∧
          Nonempty (RealChart r V (labels hj) x) := by
  filter_upwards [eventual_chart_at] with n hn
  intro j hj
  have hq := (extended_near n).self_of_nhds
  obtain ⟨r,V,hr,he,h₀,hv,hf⟩ := center_rotation (extended n) (extended_analytic n) hq.small
  refine ⟨r,V,hr,he,h₀,hv,?_⟩
  have hi : Function.Injective (r center) := by
    rw [he]
    exact (extended n center).diag_inj hq.small.le
  have hu := hn.and <| (admissible_near n center_weights).and <|
    hr.eventually_analyticAt.and <| (injective_near hr.continuousAt hi).and <|
    (least_near hr.continuousAt (center_least he)).and <|
    (center_signs hj hr he hv h₀).and <|
    ((extended_near n).and (hv.eventually_analyticAt.and hf)).eventually_nhds

  filter_upwards [hu.eventually_nhds] with a ha
  have hg : ∃ᶠ x in 𝓝 a, AlgebraicIndependent ℚ x :=
    mem_closure_iff_frequently.mp (FourGraded.algebraically_independent_real_dense 8 a)
  apply (hg.and_eventually ha).mono
  rintro x ⟨hx,hn',had,hr',hi',ho',hs',hb⟩
  have had' := had hx
  have hv' : ∀ᶠ y in 𝓝 x, ContinuousAt V y :=
    hb.mono fun _ h => h.2.1.continuousAt
  have hr'' : ∀ᶠ y in 𝓝 x, FrameAt r V y ∧ RootList n y (r y) := by
    filter_upwards [had',hb] with y h₁ ⟨h₂,h₃,h₄,h₅,h₆⟩
    refine ⟨⟨h₁,h₃,h₄,?_⟩,?_⟩
    · rw [atField,h₂.canonical h₁]
      exact h₅
    · intro i
      rw [h₁.match_weights.charpoly,← Weights.field_appendix,h₂.canonical h₁]
      exact h₆ i
  obtain ⟨_,hrank,hchart⟩ := hn' hx r hr' hi' (hr''.mono fun _ h => h.2)
    (labels hj) (labels_injective hj) ho'
  have hc := canonical_arrays_near (labels hj) had' hv'
  refine ⟨hx,hrank,hr''.mono fun _ h => h.1,hchart _ _
    (hc.mono fun _ h => h.1) (hc.mono fun _ h => h.2) ?_⟩
  have eq : arrayM (physicalWeights n) V (labels hj) x = arrayM (extended n) V (labels hj) x := by
    funext i k
    simp only [arrayM,formAt,paramsAt,hb.self_of_nhds.1.canonical had'.self_of_nhds]
  rw [eq]
  exact hs'

end Physical
end SynchronousBinary.Tsirelson.Threshold
