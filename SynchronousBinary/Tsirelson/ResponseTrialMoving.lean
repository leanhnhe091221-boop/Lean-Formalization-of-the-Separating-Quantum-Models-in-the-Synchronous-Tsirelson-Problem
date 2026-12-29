import SynchronousBinary.Tsirelson.ResponseTrialUniform
import SynchronousBinary.Tsirelson.ResponseTrialContinuous
import SynchronousBinary.Tsirelson.ResponseLiftEstimate
import SynchronousBinary.Tsirelson.GlobalCriticalGrid

/-! A limiting physical test yields uniform quantitative tests for
the moving anchors of §12. The constants precede the choice of auxiliary
algebra, of the test projections, and of the curved grid. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response
open Phys (V riesz)
open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {d : ℕ} {ι : Type*} {l : Filter ι}
  {c₀ : Moments (Fin 4)} {r₀ : Fin 4 → Band.Mat d}
  {w₀ : Fin d → Fin 4 → Band.Mat d} {g₀ : Fin d → V d}
  {c : ι → Moments (Fin 4)} {r : ι → Fin 4 → Band.Mat d}
  {w : ι → Fin d → Fin 4 → Band.Mat d} {g : ι → Fin d → V d}

namespace Lift

theorem packBound_uniform (hw : Tendsto w l (𝓝 w₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in l, ∀ i, packBound (fun k => w a k i) ≤ C := by
  let f (i : Fin 4) := packBound (fun k => w₀ k i) + 1
  have h (i : Fin 4) : ∀ᶠ a in l, packBound (fun k => w a k i) ≤ f i := by
    apply packBound_eventually (w₀ := fun k => w₀ k i)
    exact tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw k) i
  have hf (i : Fin 4) : 0 ≤ f i := add_nonneg (packBound_nonneg _) zero_le_one
  refine ⟨(∑ i, f i) + 1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg (fun i _ => hf i)) zero_lt_one,?_⟩
  filter_upwards [eventually_all.mpr h] with a ha
  intro i
  exact (ha i).trans ((Finset.single_le_sum (fun j _ => hf j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))

def quadraticGrad (c : Moments (Fin 4)) (r : Fin 4 → Band.Mat d) (z : ℝ) (i : Fin 4) :=
  (∑ j, r j) - z • (1:Band.Mat d) + (0:ℝ) • 1 + ∑ j, c i j • r j

lemma quadraticGrad_tendsto (z : ℝ) (hc : Tendsto c l (𝓝 c₀)) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun a => quadraticGrad (c a) (r a) z) l (𝓝 (quadraticGrad c₀ r₀ z)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := tendsto_pi_nhds.mp hr
  unfold quadraticGrad
  exact (((tendsto_finsetSum _ fun j _ => h j).sub tendsto_const_nhds).add
    tendsto_const_nhds).add (tendsto_finsetSum _ fun j _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc i) j).smul (h j))

theorem Test.moving {z : ℝ} (h : Test c₀ r₀ (quadraticGrad c₀ r₀ z) w₀ g₀)
    (hc : Tendsto c l (𝓝 c₀)) (hr : Tendsto r l (𝓝 r₀))
    (hw : Tendsto w l (𝓝 w₀)) (hg : Tendsto g l (𝓝 g₀))
    (H : ι → V d →L[ℝ] V d) (hU : ∀ᶠ a in l, IsUnit (H a))
    (hv : ∀ᶠ a in l, (∀ i, r a i * r a i = r a i) ∧
      (∀ i, (r a i).transpose = r a i) ∧
      (∀ k i, (w a k i).transpose = w a k i) ∧
      (∀ k i, r a i * w a k i + w a k i * r a i = w a k i) ∧
      (∀ k, ∑ i, w a k i = (riesz (H a) (g a) k).val)) :
    ∃ (C N : ℝ) (δ : ι → ℝ), 0 < C ∧ 0 ≤ N ∧ (∀ a, 0 ≤ δ a) ∧ Tendsto δ l (𝓝 0) ∧
      ∀ᶠ a in l, ∀ D : GlobalCritical.Data, D.z = z → D.b = 0 → D.c = c a →
        (∀ i j, D.c i j = D.c j i) →
        PhysicalTest D (r a) (w a) (H a) (g a) C N (δ a) := by
  obtain ⟨N,δ,hN,hδ,hl,he⟩ := h.uniform hc hr (quadraticGrad_tendsto z hc hr) hw hg
  obtain ⟨C,hC,hb⟩ := packBound_uniform hw
  refine ⟨C,N,δ,hC,hN,hδ,hl,?_⟩
  filter_upwards [he,hb,hv,hU] with a ha hbc hs hu
  intro D hz hB hD hsym
  have hp : physicalGrad D (r a) = quadraticGrad (c a) (r a) z := by
    funext i
    simp only [physicalGrad,quadraticGrad,hz,hB,hD,Pi.zero_apply]
  refine ⟨hsym,hs.1,hs.2.2.2.1,hs.2.2.1,hu,hs.2.2.2.2,hbc,?_,?_,hN⟩
  · intro i
    rw [hp,hD]
    exact (ha i).2
  · intro i
    dsimp only
    rw [hp,hD]
    exact (ha i).1

end Lift

namespace Phys
open Band Matrix
open GlobalCritical (dropDiag dropDiag_symm dropDiag_score)

variable {n : ℕ} {L : Fin 4 → V (2*n+1) → Band.Mat (2*n+1)}

private theorem shift_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E →L[ℝ] E} {x : E →L[ℝ] E} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun a => 1 + f a) l (𝓝 (1 + x)) := hf.const_add _

private theorem velocity_continuous {K : Fin 4 → V d → Band.Mat d} {x : V d}
    (ha : ∀ i, AnalyticAt ℝ (K i) x) (H : V d →L[ℝ] V d) (hH : IsUnit H)
    (g : Fin d → V d) : ContinuousAt (fun p => velocity K p.1 p.2.1 p.2.2) (x,H,g) := by
  have hi : ContinuousAt (fun p : V d × (V d →L[ℝ] V d) × (Fin d → V d) =>
    Ring.inverse p.2.1) (x,H,g) :=
      (inverse_continuous hH).tendsto.comp (continuous_snd.fst.tendsto (x,H,g))
  refine continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun i => ?_
  exact ((ha i).fderiv.continuousAt.comp continuousAt_fst).clm_apply
    (hi.clm_apply ((continuous_apply k).comp continuous_snd.snd).continuousAt)

theorem Section.physical_test (h : Section n L) :
    ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
      (∀ i j, p.1 i j = p.1 j i) → p.2 + grad (score p.1 L) p.2 = 0 →
      ∀ (z : ℝ) (v : Family (2*n+1)) (_hv : OrthoRows v) (e : Fin (2*n+1) → ℝ),
      (∀ i, Eig (SmoothTrace.anchor z p.2) (e i) (v i)) →
      ∀ {ι : Type*} {l : Filter ι} (q : ι → Edges × V (2*n+1))
        (u : ι → Family (2*n+1)) (hu : ∀ a, OrthoRows (u a)),
      Tendsto q l (𝓝 p) → Tendsto u l (𝓝 v) →
      ∃ (C N : ℝ) (δ : ι → ℝ), 0 < C ∧ 0 ≤ N ∧ (∀ a, 0 ≤ δ a) ∧ Tendsto δ l (𝓝 0) ∧
        ∀ᶠ a in l, ∀ D : GlobalCritical.Data,
          D.z = z → D.b = 0 → D.c = dropDiag (q a).1 → (∀ i j, D.c i j = D.c j i) →
          let H := 1 + hess (score (q a).1 L) (q a).2
          let g := eigVec (u a) (hu a)
          Lift.PhysicalTest D (projection L (q a).2) (velocity L (q a).2 H g) H g C N (δ a) := by
  have hp : Tendsto Prod.snd (𝓝 ((0:Edges),(0:V (2*n+1)))) (𝓝 0) :=
    continuous_snd.tendsto _
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, AnalyticAt ℝ (L i) x :=
    eventually_all.mpr fun i => (h.ha i).eventually_analyticAt
  filter_upwards [hp.eventually hd,hp.eventually h.trial_anchor,
    hp.eventually h.projection_continuous,hp.eventually h.velocity_spec.eventually_nhds,
    (h.joint_hess 0).eventually_analyticAt,invertible_near h,(invertible_near h).eventually_nhds]
    with p ha ht hr hs hh hH hi
  intro hc hx z v hv e he ι l q u hu hq hu'
  let H := fun p : Edges × V (2*n+1) => 1 + hess (score p.1 L) p.2
  let g := fun a => eigVec (u a) (hu a)
  have htest : Lift.Test (dropDiag p.1) (projection L p.2)
      (Lift.quadraticGrad (dropDiag p.1) (projection L p.2) z)
      (velocity L p.2 (H p) (eigVec v hv)) (eigVec v hv) :=
    ht (dropDiag p.1) (dropDiag_symm hc) (by rwa [dropDiag_score]) (H p)
      (by rw [dropDiag_score]) hH z v hv e he 0
  have hdc : Continuous dropDiag := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases h : i = j
    · simp only [dropDiag,h,if_true]
      exact continuous_const
    · simp only [dropDiag,h,if_false]
      exact (continuous_apply j).comp (continuous_apply i)
  have h₁ : Tendsto (fun a => dropDiag (q a).1) l (𝓝 (dropDiag p.1)) :=
    (hdc.tendsto _).comp hq.fst_nhds
  have h₂ : Tendsto (fun a => projection L (q a).2) l (𝓝 (projection L p.2)) :=
    hr.tendsto.comp hq.snd_nhds
  have h₃ : Tendsto (fun a => H (q a)) l (𝓝 (H p)) :=
    shift_limit (hh.continuousAt.tendsto.comp hq)
  have h₄ : Tendsto g l (𝓝 (eigVec v hv)) := eigVec_filter u hu v hv hu'
  have h₅ : Tendsto (fun a => velocity L (q a).2 (H (q a)) (g a)) l
      (𝓝 (velocity L p.2 (H p) (eigVec v hv))) :=
    (velocity_continuous ha (H p) hH (eigVec v hv)).tendsto.comp
      (hq.snd_nhds.prodMk_nhds (h₃.prodMk_nhds h₄))
  apply htest.moving h₁ h₂ h₅ h₄ (fun a => H (q a)) (hq.eventually hi)
  exact (hq.snd_nhds.eventually hs).mono fun a h' => h' (H (q a)) (g a)

end Phys
end SynchronousBinary.Tsirelson.Response
