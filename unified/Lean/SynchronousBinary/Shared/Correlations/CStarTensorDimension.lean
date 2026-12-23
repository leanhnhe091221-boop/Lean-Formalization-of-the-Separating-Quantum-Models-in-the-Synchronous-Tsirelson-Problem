import SynchronousBinary.Shared.Correlations.TensorDimensionBound
import SynchronousBinary.Shared.Correlations.CompletedSpatialTensor
import Mathlib.Analysis.CStarAlgebra.Hom

/-! The dimension estimate applied to actual C⋆ representations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {I A B C H K : Type*} [Fintype I]
  [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def representationIsometry (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) :
    A →ₗᵢ[ℂ] (H →L[ℂ] H) where
  toLinearMap := π.toLinearMap
  norm_map' := NonUnitalStarAlgHom.norm_map π hπ

theorem cstar_sum_dimension_bound
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ)
    (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C)
    (V : Submodule ℂ A) [FiniteDimensional ℂ V] (a : I → V) (b : I → B) :
    ‖∑ j, α (a j) * β (b j)‖ ≤ (Module.finrank ℂ V : ℝ) *
      ‖∑ j, completedSpatial (π (a j)) (ρ (b j))‖ := by
  let R : V →ₗ[ℂ] B →ₗ[ℂ] C :=
    (LinearMap.mul ℂ C).compl₁₂ (α.toLinearMap.comp V.subtype) β.toLinearMap
  have hR (x : V) (y : B) : ‖R x y‖ ≤ ‖x‖*‖y‖ := by
    change ‖α (x : A) * β y‖ ≤ ‖(x : A)‖*‖y‖
    exact (norm_mul_le _ _).trans (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le α (x : A))
      (NonUnitalStarAlgHom.norm_apply_le β y) (norm_nonneg _) (norm_nonneg _))
  rw [completedSpatial_sum_norm]
  exact bilinear_norm_le_dimension_spatial
    ((representationIsometry π hπ).comp V.subtypeₗᵢ) (representationIsometry ρ hρ) R hR a b

end SynchronousBinary.GrowthAnalysis
