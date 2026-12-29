import SynchronousBinary.Tsirelson.ResponseTrialTest
import SynchronousBinary.Tsirelson.SmoothTraceAnchor

/-! Stability of the physical directions under simultaneous changes of
point, coefficient matrix and simple spectral basis. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d n : ℕ} {ι : Type*} {l : Filter ι}

private theorem filter_apply {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : ι → U →L[ℝ] W} {B : U →L[ℝ] W}
    {x : ι → U} {y : U} (h : Tendsto A l (𝓝 B)) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun k => A k (x k)) l (𝓝 (B y)) := by
  have hc : Continuous (fun z : (U →L[ℝ] W) × U => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (h.prodMk_nhds hx)

theorem eigVec_filter (v : ι → Family d) (hv : ∀ a, OrthoRows (v a))
    (w : Family d) (hw : OrthoRows w) (hl : Tendsto v l (𝓝 w)) :
    Tendsto (fun a => eigVec (v a) (hv a)) l (𝓝 (eigVec w hw)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  apply tendsto_subtype_rng.mpr
  have hc : Continuous (fun w : Family d =>
      vecMulVec (w i) (w i) - (1/(d:ℝ)) • (1 : Mat d)) := by
    apply continuous_matrix
    intro a b
    simp only [Matrix.sub_apply,vecMulVec_apply]
    fun_prop
  exact (hc.tendsto w).comp hl

theorem eigVec_anchor (x : V d) (z : ℝ) (v : Family d) (hv : OrthoRows v) (e : Fin d → ℝ)
    (he : ∀ i, Eig (SmoothTrace.anchor z x) (e i) (v i)) (i : Fin d) :
    Commute (eigVec v hv i).val x.val := by
  refine eigVec_commute x v hv (fun i => 2*(e i-z)) ?_ i
  intro j
  have h : SmoothTrace.anchor z x *ᵥ (v j) = e j • v j := funext (he j)
  rw [SmoothTrace.anchor,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec] at h
  have hh : x.val *ᵥ (v j) = (2*(e j-z)) • v j := by
    rw [mul_smul,sub_smul,←h]
    module
  exact congrFun hh

variable {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.velocity_filter (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ H : V (2*n+1) →L[ℝ] V (2*n+1), IsUnit H →
      ∀ (g : Fin (2*n+1) → V (2*n+1)) (X : ι → V (2*n+1))
        (A : ι → V (2*n+1) →L[ℝ] V (2*n+1)) (G : ι → Fin (2*n+1) → V (2*n+1)),
      Tendsto X l (𝓝 x) → Tendsto A l (𝓝 H) → Tendsto G l (𝓝 g) →
      Tendsto (fun j => velocity L (X j) (A j) (G j)) l (𝓝 (velocity L x H g)) := by
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, AnalyticAt ℝ (L i) x :=
    eventually_all.mpr fun i => (h.ha i).eventually_analyticAt
  filter_upwards [hd] with x ha
  intro H hu g X A G hx hA hG
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun i => ?_
  have hi := (inverse_continuous hu).tendsto.comp hA
  exact filter_apply ((ha i).fderiv.continuousAt.tendsto.comp hx)
    (filter_apply hi (tendsto_pi_nhds.mp hG k))

theorem Section.projection_continuous (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ContinuousAt (projection L) x := by
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, AnalyticAt ℝ (L i) x :=
    eventually_all.mpr fun i => (h.ha i).eventually_analyticAt
  filter_upwards [hd] with x ha
  refine continuousAt_pi.mpr fun i => ?_
  exact (continuousAt_const.add (ha i).continuousAt).const_smul (1/2:ℝ)

theorem Section.trial_anchor (h : Section n L) :
    ∀ᶠ x in 𝓝 0, ∀ c : Edges, (∀ i j, c i j = c j i) →
      x + grad (score c L) x = 0 →
      ∀ H : V (2*n+1) →L[ℝ] V (2*n+1), H = 1 + hess (score c L) x → IsUnit H →
      ∀ (z : ℝ) (v : Family (2*n+1)) (hv : OrthoRows v) (e : Fin (2*n+1) → ℝ),
        (∀ i, Eig (SmoothTrace.anchor z x) (e i) (v i)) → ∀ b : Fin 4 → ℝ,
        let R := projection L x
        Lift.Test c R (fun i => (∑ j, R j) - z • 1 + b i • 1 + ∑ j, c i j • R j)
          (velocity L x H (eigVec v hv)) (eigVec v hv) := by
  filter_upwards [h.trial_test] with x h'
  intro c hc hx H hH hu z v hv e he b
  exact h' c hc hx H hH hu _ (eigVec_anchor x z v hv e he) z b

end SynchronousBinary.Tsirelson.Response.Phys
