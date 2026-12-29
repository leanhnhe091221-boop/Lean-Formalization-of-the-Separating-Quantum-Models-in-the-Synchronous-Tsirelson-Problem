import SynchronousBinary.Tsirelson.ResponseLiftTrial
import SynchronousBinary.Tsirelson.ResponseLiftBound

/-! Operator norm bounds for the test directions in (12.6), uniform
over the auxiliary algebra and the moving physical coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open Filter Topology
open scoped Matrix.Norms.Frobenius
variable {d : ℕ}

def packBound (w : Fin d → Band.Mat d) : ℝ :=
  ∑ j, ∑ i, ∑ k, ‖w k i j‖ * (1/2:ℝ)

lemma packBound_continuous (d : ℕ) : Continuous (packBound (d := d)) := by
  unfold packBound
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun k _ => ?_
  have he : Continuous (fun M : Band.Mat d => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (he.comp (continuous_apply k)).norm.mul continuous_const

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B]

theorem pack_norm_le (p : B ≃⋆ₐ[ℂ] Mat A d) (w : Fin d → Band.Mat d)
    (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i)) :
    ‖p.symm (pack (center Q) w)‖ ≤ packBound w := by
  let e : B ≃⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) A := p.trans CStarMatrix.ofMatrixStarAlgEquiv
  rw [← StarAlgEquiv.norm_map e]
  change ‖CStarMatrix.ofMatrix (p (p.symm (pack (center Q) w)))‖ ≤ packBound w
  rw [p.apply_symm_apply]
  apply (Physical.norm_entries _).trans
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  change ‖(∑ k, tensor (w k) (center Q k)) i j‖ ≤ _
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [tensor_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (Phys.norm_center Q hq k) (norm_nonneg _)

theorem packBound_eventually {ι : Type*} {l : Filter ι}
    {w : ι → Fin d → Band.Mat d} {w₀ : Fin d → Band.Mat d}
    (hw : Tendsto w l (𝓝 w₀)) :
    ∀ᶠ a in l, packBound (w a) ≤ packBound w₀ + 1 :=
  ((packBound_continuous d).continuousAt.tendsto.comp hw).eventually
    (ge_mem_nhds (lt_add_one _))

theorem pack_norm_eventually {ι : Type*} {l : Filter ι}
    {w : ι → Fin d → Fin 4 → Band.Mat d} {w₀ : Fin d → Fin 4 → Band.Mat d}
    (hw : Tendsto w l (𝓝 w₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in l, ∀ {A B : Type*} [CStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] [CStarAlgebra B] (p : B ≃⋆ₐ[ℂ] Mat A d)
      (Q : Fin d → A), (∀ k, IsStarProjection (Q k)) → ∀ i,
      ‖p.symm (pack (center Q) (fun k => w a k i))‖ ≤ C := by
  let c (i : Fin 4) := packBound (fun k => w₀ k i) + 1
  have h (i : Fin 4) : ∀ᶠ a in l, packBound (fun k => w a k i) ≤ c i := by
    apply packBound_eventually (w₀ := fun k => w₀ k i)
    exact tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw k) i
  have hc (i : Fin 4) : 0 ≤ c i := by unfold c packBound; positivity
  refine ⟨(∑ i, c i) + 1,add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => hc i)) zero_lt_one,?_⟩
  filter_upwards [eventually_all.mpr h] with a ha
  intro A B _ _ _ _ p Q hq i
  exact (pack_norm_le p _ Q hq).trans ((ha i).trans ((Finset.single_le_sum
    (fun j _ => hc j) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)))

end SynchronousBinary.Tsirelson.Response.Lift
