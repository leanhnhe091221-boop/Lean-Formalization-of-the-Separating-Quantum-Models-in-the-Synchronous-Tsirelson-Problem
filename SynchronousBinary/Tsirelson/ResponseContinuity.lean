import SynchronousBinary.Tsirelson.ResponseSpectral
import SynchronousBinary.Tsirelson.ContrastJoint

/-! Continuity of the physical response on the invertible locus.
The scalar rescaling rules are exact, including at scale zero. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d n : ℕ}

theorem score_smul (t : ℝ) (c : Edges) (L : Fin 4 → V d → Mat d) :
    score (t • c) L = t • score c L := by
  funext x
  simp only [score,symScore,Pi.smul_apply,smul_eq_mul]
  ring

theorem grad_smul (t : ℝ) (f : V d → ℝ) : grad (t • f) = t • grad f := by
  funext x
  simp only [grad,fderiv_const_smul_field,Pi.smul_apply,map_smul]

section General
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem scale_jacobian (t : ℝ) (g : U → U) (x : U) :
    fderiv ℝ (t • g) x = t • fderiv ℝ g x := by rw [fderiv_const_smul_field]; rfl

variable [CompleteSpace U]

theorem inverse_continuous {H : U →L[ℝ] U} (hu : IsUnit H) : ContinuousAt Ring.inverse H :=
  NormedRing.inverse_continuousAt hu.unit

theorem isUnit_near_zero {P : Type*} [TopologicalSpace P] {x : P}
    {H : P → U →L[ℝ] U} (hc : ContinuousAt H x) (hz : H x = 0) :
    ∀ᶠ y in 𝓝 x, IsUnit (1 + H y) := by
  have ht : Tendsto (fun y => 1 + H y) (𝓝 x) (𝓝 1) := by
    simpa [hz] using! hc.tendsto.const_add 1
  exact ht.eventually (Units.isOpen.mem_nhds isUnit_one)

theorem inverse_fst_continuous {P : Type*} [TopologicalSpace P] {H : U →L[ℝ] U}
    (hu : IsUnit H) (y : P) :
    ContinuousAt (fun z : (U →L[ℝ] U) × P => Ring.inverse z.1) (H,y) :=
  (inverse_continuous hu).tendsto.comp (continuous_fst.continuousAt (x := (H,y))).tendsto

end General

theorem hess_smul (t : ℝ) (f : V d → ℝ) : hess (t • f) = t • hess f := by
  funext x
  simp only [hess,grad_smul,Pi.smul_apply]
  exact scale_jacobian t (grad f) x

theorem Section.hess_scaled {L : Fin 4 → V (2*n+1) → Mat (2*n+1)} (_h : Section n L) :
    ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ∀ (t : ℝ) (c : Edges),
      grad (score (t • c) L) x = t • grad (score c L) x ∧
      hess (score (t • c) L) x = t • hess (score c L) x := by
  filter_upwards with x
  intro t c
  simp only [score_smul,grad_smul,hess_smul,Pi.smul_apply,and_self]

theorem response_continuous {H : V d →L[ℝ] V d} (hu : IsUnit H) (g : Fin d → V d) :
    ContinuousAt (fun z => response z.1 z.2) (H,g) := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  have hx : ContinuousAt (fun z : (V d →L[ℝ] V d) × (Fin d → V d) => z.2 i) (H,g) :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have hy : ContinuousAt (fun z : (V d →L[ℝ] V d) × (Fin d → V d) => z.2 j) (H,g) :=
    ((continuous_apply j).comp continuous_snd).continuousAt
  have hr : ContinuousAt (fun z : (V d →L[ℝ] V d) × (Fin d → V d) => Ring.inverse z.1)
      (H,g) := inverse_fst_continuous hu g
  exact ((dual d).continuous.continuousAt.comp hx).clm_apply (hr.clm_apply hy)

theorem invertible_near {L : Fin 4 → V (2*n+1) → Mat (2*n+1)} (h : Section n L) :
    ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
      IsUnit (1 + hess (score p.1 L) p.2) := by
  have hz : hess (score 0 L) 0 = 0 := by
    have hs : score 0 L = fun _ => (0:ℝ) := by funext x; simp [score,symScore]
    have hg : grad (score 0 L) = fun _ => 0 := by funext x; simp [grad,hs]
    rw [hess,hg,fderiv_const_apply]
  exact isUnit_near_zero (h.joint_hess 0).continuousAt hz
end SynchronousBinary.Tsirelson.Response.Phys
