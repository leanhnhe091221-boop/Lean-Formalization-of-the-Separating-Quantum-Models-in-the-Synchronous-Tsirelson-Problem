import SynchronousBinary.Tsirelson.ContrastGrid
import SynchronousBinary.Tsirelson.EmbeddingEstimates

/-! Combining the physical tangent tests with the smooth comparison
and the corner estimates. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem local_comparisons_of_trials (tr : LocalTrials) : LocalComparisons := by
  intro n hn L hL β hb
  have hp : ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
      (∀ i, IsStarProjection (projection L p.2 i)) ∧
      ∑ i, projection L p.2 i = SmoothTrace.anchor (level n) p.2 :=
    (continuous_snd.tendsto ((0:Edges),(0:V (2*n+1)))).eventually hL.projection_near
  filter_upwards [tr n hn L hL,local_response_bound hL,hp.eventually_nhds]
    with p ht hclose hp'
  intro hsym hstat c hc w hw s _ heig X Q hQ l err herr
  obtain ⟨η,hη,hη',he⟩ := accuracy_parameter (2*n+1) herr
  obtain ⟨C,k,hC,hvc,hk,ht'⟩ :=
    ht hsym hstat w hw s heig (velocityConstant c) η hη
  obtain ⟨b,hb',hradii⟩ := Lift.radii C hC hη
  obtain ⟨k',hk',hsmall⟩ := small_error l C (gapCap s) hb' he
  refine ⟨min k k', lt_min hk hk',?_⟩
  filter_upwards [ht',hclose w hw err herr,
    (continuous_fst.tendsto (p,w)).eventually hp'] with q htrial hresp hproj
  intro κ hk₀ α r ε μ δ hm hk₁ hk₂ hu hd hd' hgrid _ t hi hv hv' hs hg hphase U D R hst ctrl
  obtain ⟨hk₃,hk₄⟩ := lt_min_iff.mp hk₀
  obtain ⟨htb,hγ,herr'⟩ := hsmall κ δ hk₁ hk₄ hd hd'
  have hz : level n = κ * U + 1/2 := by
    unfold U
    rw [mul_div_cancel₀ _ hk₁.ne',sub_add_cancel]
  have hpar : Lift.CornerParameters (level n) κ β U μ δ t l (gapCap s) κ :=
    ⟨hz,hu,hm,hb,hk₁,hk₂,⟨hd,by nlinarith⟩,hd'.le,hi,hs,(gapCap_pos s).le,hg,hphase⟩
  have hdiag : ∀ i, Eig (∑ j, R j) (t i) (q.2 i) := by
    unfold R
    rw [hproj.2]
    exact hv'
  obtain ⟨hunit,hclose'⟩ := hresp hv
  exact Lift.estimates X (Nat.succ_pos _) Q hQ α r ε hpar hC hη hη' hγ htb hradii
    R hproj.1 q.2 hv hdiag _ hunit _ hclose' hc hvc hst ctrl
    (curved_gradient_small α r ε hm hb hk₁ hk₂ hd hd'.le hz)
    (htrial hv α r ε μ β U κ δ hk₁ hk₃ hd hd' hgrid) herr'

end SynchronousBinary.Tsirelson.Response.Phys

