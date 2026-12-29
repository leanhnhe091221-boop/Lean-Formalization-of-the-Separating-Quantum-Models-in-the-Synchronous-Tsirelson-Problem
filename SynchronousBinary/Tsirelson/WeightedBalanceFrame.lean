import SynchronousBinary.Tsirelson.WeightedBalanceMinor
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Instances.Matrix

/-! Compactness of singular frames and continuity of the relevant minors. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module LinearMap
set_option maxHeartbeats 450000

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open Filter Topology

theorem compact_frames :
    IsCompact {e : idx H → H | Orthonormal ℂ e} := by
  let S := {e : idx H → H | Orthonormal ℂ e}
  have hc : IsClosed S := by
    have he : S = ⋂ i, ⋂ j, {e : idx H → H |
        inner ℂ (e i) (e j) = if i = j then 1 else 0} := by
      ext x
      simp only [S,Set.mem_ofPred_eq, Set.mem_iInter,orthonormal_iff_ite]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  let : ProperSpace H := FiniteDimensional.proper ℂ H
  apply (isCompact_closedBall (0 : idx H → H) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (hx.1 i).le

theorem as_basis {e : idx H → H} (h : Orthonormal ℂ e) :
    ∃ b : OrthonormalBasis (idx H) ℂ H, ⇑b = e := by
  have hs := h.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [idx])
  exact ⟨OrthonormalBasis.mk h hs.ge, OrthonormalBasis.coe_mk h hs.ge⟩

theorem continuous_minor (V : Submodule ℂ H) (s : idx V → idx H) :
    Continuous (fun e : idx H → H => ‖(minor V (e ∘ s)).det‖) := by
  apply Continuous.norm
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_apply (s i)).inner continuous_const

end SynchronousBinary.Tsirelson.Weighted.Balance
