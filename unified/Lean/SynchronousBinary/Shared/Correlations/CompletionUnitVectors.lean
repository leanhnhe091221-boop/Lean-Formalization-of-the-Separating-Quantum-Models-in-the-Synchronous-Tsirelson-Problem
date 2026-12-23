import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Tactic.Linarith

/-! Unit vectors in a completion are approximated by unit vectors of the original space. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open NormedSpace UniformSpace Completion
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma dist_normalize_le (x y : V) (hx : ‖x‖ = 1) (hy : y ≠ 0) :
    dist (normalize y) x ≤ 2 * dist y x := by
  have he : normalize y - y = (1 - ‖y‖) • normalize y := by
    rw [sub_smul, one_smul, norm_smul_normalize]
  have hn : dist (normalize y) y = |1 - ‖y‖| := by
    rw [dist_eq_norm, he, norm_smul, norm_normalize hy, mul_one, Real.norm_eq_abs]
  have hb : |1 - ‖y‖| ≤ dist y x := by
    simpa only [hx, abs_sub_comm, ← dist_eq_norm] using abs_norm_sub_norm_le y x
  calc
    dist (normalize y) x ≤ dist (normalize y) y + dist y x := dist_triangle _ _ _
    _ ≤ 2 * dist y x := by rw [hn]; linarith

theorem exists_unit_vector_near_completion (ξ : Completion V) (hξ : ‖ξ‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x : V, ‖x‖ = 1 ∧ dist (x : Completion V) ξ < ε := by
  obtain ⟨y, hy⟩ := (Completion.denseRange_coe (α := V)).exists_dist_lt ξ
    (show 0 < min (ε/2) (1/2 : ℝ) from lt_min (by positivity) (by norm_num))
  have hy0 : y ≠ 0 := by
    intro h
    subst y
    simp only [Completion.coe_zero, dist_zero_right, hξ] at hy
    have := hy.trans_le (min_le_right _ _)
    norm_num at this
  have he : ((normalize y : V) : Completion V) = normalize (y : Completion V) := by
    simp [NormedSpace.normalize, Completion.coe_smul]
  refine ⟨normalize y, norm_normalize hy0, ?_⟩
  rw [he]
  have hco : (y : Completion V) ≠ 0 := by
    intro h
    have hn : ‖y‖ = 0 := by rw [← Completion.norm_coe, h, norm_zero]
    exact hy0 (norm_eq_zero.mp hn)
  have hb := dist_normalize_le ξ (y : Completion V) hξ hco
  rw [dist_comm ξ] at hy
  have hh := hy.trans_le (min_le_left _ _)
  linarith

end SynchronousBinary.GrowthAnalysis
