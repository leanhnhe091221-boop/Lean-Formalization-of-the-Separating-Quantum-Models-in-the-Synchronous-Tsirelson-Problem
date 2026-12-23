import SynchronousBinary.Shared.Projections.VectorStateClosure
import Mathlib.Analysis.Convex.Combination

/-! Convert the closed convex hull statement into explicit finite vector mixtures. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open scoped InnerProductSpace
variable {I H : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem exists_finite_vector_mixture (T : I → H →L[ℂ] H) (m : I → ℝ)
    (hm : m ∈ closure (convexHull ℝ (vectorMomentSet T))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (ξ : J → H),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖ξ j‖ = 1) ∧
      ∀ i, |(∑ j, w j * (inner ℂ (T i (ξ j)) (ξ j)).re) - m i| < ε := by
  classical
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hm ε hε
  obtain ⟨J, hJ, w, y, hw, hw1, hy, he⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose ξ hξ hyξ using hy
  refine ⟨J, hJ, w, ξ, hw, hw1, hξ, fun i => ?_⟩
  rw [dist_comm] at hd
  have h := (dist_le_pi_dist z m i).trans_lt hd
  rw [← he] at h
  simpa only [dist_eq_norm, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Real.norm_eq_abs, hyξ] using h

end SynchronousBinary.GrowthAnalysis
