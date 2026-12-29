import SynchronousBinary.Tsirelson.WeightedBalanceEnergy
import SynchronousBinary.Tsirelson.WeightedBalanceMinDeriv
import SynchronousBinary.Tsirelson.WeightedBalanceCompact

/-! Quantitative balancing of finite-dimensional configurations of
subspaces. One common change of coordinates preserves every inclusion. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module LinearMap
set_option maxHeartbeats 450000

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {I : Type} [Fintype I]

/-- If no intersection test exceeds its dimension by more than δ and the
total weighted dimension is at least the ambient dimension minus δ, the
trace of the squared balancing error is at most 6δ times one plus the
total weight. -/
theorem balance (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : I → Submodule ℂ H) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ W : Submodule ℂ H, ∑ i, w i * (finrank ℂ (V i ⊓ W : Submodule ℂ H) : ℝ) ≤
      (finrank ℂ W : ℝ) + δ)
    (ht : (finrank ℂ H : ℝ) - δ ≤ ∑ i, w i * (finrank ℂ (V i) : ℝ)) :
    ∃ g : H ≃ₗ[ℂ] H,
      let R : H →L[ℂ] H := (∑ i, w i • ((V i).map g.toLinearMap).starProjection) - 1
      (LinearMap.trace ℂ H (R.toLinearMap * R.toLinearMap)).re ≤
        6 * δ * ((∑ i, w i) + 1) := by
  obtain ⟨C,hC⟩ := energy_bound w hw V δ hδ hs ht
  obtain ⟨g,hg⟩ := exists_minimum w V δ hδ C hC
  exact ⟨g,balance_of_min w hw V δ hδ g hg⟩

end SynchronousBinary.Tsirelson.Weighted.Balance
