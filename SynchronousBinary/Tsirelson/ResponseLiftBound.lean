import SynchronousBinary.Tsirelson.ResponseLiftScore
import SynchronousBinary.Tsirelson.PhysicalAmplify

/-! Uniform boundedness of the trial vectors in §12.3, independently of
the auxiliary algebra, including for moving physical Hessians. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Phys
open Lift (center center_star center_sq)
open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {d : ℕ} {A : Type*} [CStarAlgebra A]

lemma norm_center (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i)) (i : Fin d) :
    ‖center Q i‖ ≤ 1/2 := by
  nontriviality A
  have h : ‖star (center Q i) * center Q i‖ = ‖center Q i‖ * ‖center Q i‖ :=
    CStarRing.norm_star_mul_self
  rw [(center_star hq i).star_eq,center_sq (fun j => (hq j).isIdempotentElem) i,
    norm_smul,norm_one,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at h
  nlinarith only [h]

def ampBound (W : Fin d → V d) : ℝ :=
  ∑ j, ∑ i, ∑ k, ‖(W k).val i j‖ * (1/2:ℝ)

lemma ampBound_continuous (d : ℕ) : Continuous (ampBound (d:=d)) := by
  unfold ampBound
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun k _ => ?_
  have he : Continuous (fun M : Band.Mat d => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (he.comp (continuous_subtype_val.comp (continuous_apply k))).norm.mul continuous_const

variable [PartialOrder A] [StarOrderedRing A]

theorem amp_norm_le (W : Fin d → V d) (Q : Fin d → A)
    (hq : ∀ i, IsStarProjection (Q i)) :
    ‖CStarMatrix.ofMatrix (amp W (center Q))‖ ≤ ampBound W := by
  apply (Physical.norm_entries _).trans
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  change ‖amp W (center Q) i j‖ ≤ _
  rw [amp,Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Lift.tensor_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_center Q hq k) (norm_nonneg _)

private lemma inv_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : E →L[ℝ] E} (hx : IsUnit x) :
    ContinuousAt Ring.inverse x := by
  obtain ⟨u,rfl⟩ := hx
  exact NormedRing.inverse_continuousAt u

private lemma inv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : (Fin d → E) → ℝ) (hF : Continuous F) {H : E →L[ℝ] E}
    (hH : IsUnit H) (g : Fin d → E) :
    ∀ᶠ (p : (E →L[ℝ] E) × (Fin d → E)) in 𝓝 (H,g), IsUnit p.1 ∧
      F (fun i => Ring.inverse p.1 (p.2 i)) ≤ F (fun i => Ring.inverse H (g i)) + 1 := by
  have ha := inv_cont hH
  have hp : ContinuousAt (Prod.fst : (E →L[ℝ] E) × (Fin d → E) → (E →L[ℝ] E)) (H,g) :=
    continuousAt_fst
  have hu : ∀ᶠ x in 𝓝 H, IsUnit x := Units.isOpen.mem_nhds hH
  have hr : ContinuousAt (fun p : (E →L[ℝ] E) × (Fin d → E) =>
      fun i => Ring.inverse p.1 (p.2 i)) (H,g) := by
    apply continuousAt_pi.mpr
    intro i
    have hb : ContinuousAt (fun p : (E →L[ℝ] E) × (Fin d → E) => p.2 i) (H,g) :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    exact (ha.comp hp).clm_apply hb
  exact (hp.eventually hu).and ((hF.continuousAt.comp hr).eventually (ge_mem_nhds (lt_add_one _)))

theorem riesz_bound {H : V d →L[ℝ] V d} (hH : IsUnit H) (g : Fin d → V d) :
    ∀ᶠ p in 𝓝 (H,g), IsUnit p.1 ∧
      ampBound (riesz p.1 p.2) ≤ ampBound (riesz H g) + 1 :=
  inv_bound ampBound (ampBound_continuous d) hH g

end SynchronousBinary.Tsirelson.Response.Phys
