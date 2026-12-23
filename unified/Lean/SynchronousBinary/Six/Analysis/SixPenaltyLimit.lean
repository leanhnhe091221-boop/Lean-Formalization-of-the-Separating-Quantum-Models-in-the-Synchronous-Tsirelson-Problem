import SynchronousBinary.Six.Analysis.SixRelaxedScore

/-! A compact penalty limit. The same competitor survives both requirements:
its nonnegative zeroth-order cost vanishes and its first-order score dominates.
There is no assertion that a sequence of deficits divided by the scale vanishes. -/
noncomputable section
namespace SynchronousBinary.Six
open Filter Set
open scoped Topology

theorem compact_penalty_limit {V W κ : Type*} [TopologicalSpace V] [TopologicalSpace W]
    (K : Set V) (hK : IsCompact K) (cost : V → ℝ) (cont : Continuous cost) (pos : ∀ v ∈ K, 0 ≤ cost v)
    (value : W → V → ℝ) (cv : Continuous (fun p : W × V => value p.1 p.2))
    (src : V) {L : Filter κ} [L.NeBot] (ε : κ → ℝ) (par : κ → W) (p : W)
    (hε : Tendsto ε L (𝓝 0)) (hp : Tendsto par L (𝓝 p)) (hpos : ∀ᶠ i in L, 0 < ε i)
    (h : ∀ᶠ i in L, ∃ v ∈ K, cost v ≤ ε i*(value (par i) v - value (par i) src)) :
    ∃ v ∈ K, cost v = 0 ∧ value p src ≤ value p v := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set ((ℝ × W) × K) := {a | cost a.2.val ≤ a.1.1*(value a.1.2 a.2.val - value a.1.2 src) ∧ value a.1.2 src ≤ value a.1.2 a.2.val}
  have ct : Continuous (fun a : (ℝ × W) × K => value a.1.2 a.2.val) :=
    cv.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have cs : Continuous (fun a : (ℝ × W) × K => value a.1.2 src) :=
    cv.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)
  have hS : IsClosed S := (isClosed_le (cont.comp (continuous_subtype_val.comp continuous_snd))
    ((continuous_fst.comp continuous_fst).mul (ct.sub cs))).inter (isClosed_le cs ct)
  have hv : (0,p) ∈ Prod.fst '' S := by
    apply (isClosedMap_fst_of_compactSpace _ hS).mem_of_tendsto (hε.prodMk_nhds hp)
    filter_upwards [hpos,h] with i hi hi'
    obtain ⟨v,hv,hc⟩ := hi'
    refine ⟨⟨(ε i,par i),⟨v,hv⟩⟩, ⟨hc,?_⟩,rfl⟩
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hi).mp ((pos v hv).trans hc))
  obtain ⟨⟨_,v⟩,⟨hc,hs⟩,eq⟩ := hv
  change _ = (0,p) at eq
  cases eq
  exact ⟨v,v.property,le_antisymm (by simpa using hc) (pos v v.property),hs⟩

end SynchronousBinary.Six
