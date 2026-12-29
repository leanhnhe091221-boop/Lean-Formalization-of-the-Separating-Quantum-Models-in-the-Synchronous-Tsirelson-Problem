import SynchronousBinary.Tsirelson.ContrastComparison
import SynchronousBinary.Tsirelson.ResponseLiftTrials
import SynchronousBinary.Tsirelson.ResponseTrialMoving

/-! The physical trial test, the threshold comparison and the
simple-spectrum limit together yield the case-II chain response. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem local_trials : LocalTrials := by
  intro n _ L hL
  filter_upwards [hL.physical_test] with p hp
  intro hc hx w hw s hs M η hη
  let l := Filter.comap (Subtype.val : OrthoPoint (2*n+1) → TestPoint (2*n+1)) (𝓝 (p,w))
  have hl : Tendsto (Subtype.val : OrthoPoint (2*n+1) → TestPoint (2*n+1)) l (𝓝 (p,w)) :=
    tendsto_comap
  obtain ⟨K,N,ρ,_,_,hρ,hlim,htrial⟩ := hp hc hx (level n) w hw s hs
    (fun q : OrthoPoint (2*n+1) => q.val.1) (fun q => q.val.2) (fun q => q.property)
    ((continuous_fst.tendsto (p,w)).comp hl) ((continuous_snd.tendsto (p,w)).comp hl)
  let C := max K (max 1 M)
  have hk : K ≤ C := le_max_left _ _
  obtain ⟨b,hb,he⟩ := Lift.trial_error_small (2*n+1) C N hη
  refine ⟨C,b,le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),hb,?_⟩
  have hall := eventually_comap.mp ((hlim.eventually (gt_mem_nhds hb)).and htrial)
  filter_upwards [hall] with q hq
  intro hv α r ε μ β U κ δ hk₁ hk₂ hd hd' hgrid
  obtain ⟨hsmall,ht⟩ := hq ⟨q,hv⟩ rfl
  let D := curvedData (level n) α r ε κ β U μ δ
  have hc' : D.c = GlobalCritical.dropDiag q.1.1 := by
    rw [←hgrid]
    rfl
  have hsym : ∀ i j, D.c i j = D.c j i := by
    rw [hc',← hgrid]
    exact GlobalCritical.dropDiag_symm (phaseGrid_symm α r ε β μ κ δ)
  have hphys := ht D rfl rfl hc' hsym
  intro A B _ _ _ _ _ _ _ _ θ τ
  exact (hphys.enlarge hk).trials_le (mul_pos hk₁ hd)
    (he κ δ (ρ ⟨q,hv⟩) hk₁ hk₂ hd hd' (hρ _) hsmall) θ τ

/-- Theorem 12.1 in the form used for the positive-parameter limit. -/
theorem anchor_transfers (phys : Threshold.Physical.PhysicalInputFive) : AnchorTransfers :=
  anchors_of_local phys (local_comparisons_of_trials local_trials)

/-- Lemma 13.1 in the case-II blocks, with the actual restricted source. -/
theorem chain_response (phys : Threshold.Physical.PhysicalInputFive) :
    Band.ChainResponse (fun _ => Restricted.FaceTransfers) :=
  chain_of_anchors (anchor_transfers phys)

end SynchronousBinary.Tsirelson.Response.Phys

