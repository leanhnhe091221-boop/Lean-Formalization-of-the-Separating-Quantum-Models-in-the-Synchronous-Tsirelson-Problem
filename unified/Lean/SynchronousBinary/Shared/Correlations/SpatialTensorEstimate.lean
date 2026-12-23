import SynchronousBinary.Shared.Correlations.FiniteDimensionalCoordinates
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Concrete Hilbert-space tensor estimates. These are estimates for actual
operators, independent of any definition of a maximal tensor norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
namespace SynchronousBinary.GrowthAnalysis
open scoped TensorProduct InnerProductSpace
variable {I H K : Type*} [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def spatialSum (a : I → H →L[ℂ] H) (b : I → K →L[ℂ] K) :
    (H ⊗[ℂ] K) →L[ℂ] (H ⊗[ℂ] K) := ∑ j, TensorProduct.mapL (a j) (b j)

theorem spatialSum_inner (a : I → H →L[ℂ] H) (b : I → K →L[ℂ] K)
    (x y : H) (η ζ : K) :
    ⟪y ⊗ₜ[ℂ] η, spatialSum a b (x ⊗ₜ[ℂ] ζ)⟫_ℂ =
      ⟪y, (∑ j, ⟪η, b j ζ⟫_ℂ • a j) x⟫_ℂ := by
  simp only [spatialSum, sum_apply, TensorProduct.mapL_tmul,
    inner_sum, TensorProduct.inner_tmul, smul_apply, inner_smul_right]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem spatialSum_slice_norm (a : I → H →L[ℂ] H) (b : I → K →L[ℂ] K) (η ζ : K) :
    ‖∑ j, ⟪η, b j ζ⟫_ℂ • a j‖ ≤ ‖spatialSum a b‖ * ‖η‖ * ‖ζ‖ := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
  intro x y hx hy
  calc
    (⟪(∑ j, ⟪η, b j ζ⟫_ℂ • a j) x, y⟫_ℂ).re =
        (⟪y, (∑ j, ⟪η, b j ζ⟫_ℂ • a j) x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    _ ≤ ‖⟪y, (∑ j, ⟪η, b j ζ⟫_ℂ • a j) x⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖⟪y ⊗ₜ[ℂ] η, spatialSum a b (x ⊗ₜ[ℂ] ζ)⟫_ℂ‖ := by rw [spatialSum_inner]
    _ ≤ ‖y ⊗ₜ[ℂ] η‖ * ‖spatialSum a b (x ⊗ₜ[ℂ] ζ)‖ := norm_inner_le_norm (𝕜 := ℂ) (y ⊗ₜ[ℂ] η) (spatialSum a b (x ⊗ₜ[ℂ] ζ))
    _ ≤ ‖y ⊗ₜ[ℂ] η‖ * (‖spatialSum a b‖ * ‖x ⊗ₜ[ℂ] ζ‖) :=
      mul_le_mul_of_nonneg_left ((spatialSum a b).le_opNorm _) (norm_nonneg _)
    _ = ‖spatialSum a b‖ * ‖η‖ * ‖ζ‖ := by
      rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul, hx, hy]
      ring

end SynchronousBinary.GrowthAnalysis
