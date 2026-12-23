import SynchronousBinary.Shared.Correlations.CompletedOperator
import SynchronousBinary.Shared.Correlations.SpatialTensorEstimate
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Spatial products on the completed Hilbert tensor product, including
the star law needed for the C⋆ power argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open scoped TensorProduct InnerProductSpace
open UniformSpace
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev CompletedTensor := Completion (H ⊗[ℂ] K)

def completedSpatial (a : H →L[ℂ] H) (b : K →L[ℂ] K) :
    CompletedTensor (H := H) (K := K) →L[ℂ] CompletedTensor (H := H) (K := K) :=
  completionEnd (TensorProduct.mapL a b)

omit [CompleteSpace H] [CompleteSpace K] in
theorem completedSpatial_eq_completion (a : H →L[ℂ] H) (b : K →L[ℂ] K) :
    completedSpatial a b = (TensorProduct.mapL a b).completion := rfl

omit [CompleteSpace H] [CompleteSpace K] in
@[simp] theorem completedSpatial_coe (a : H →L[ℂ] H) (b : K →L[ℂ] K) (x : H ⊗[ℂ] K) :
    completedSpatial a b (x : CompletedTensor) =
      (TensorProduct.mapL a b x : CompletedTensor) := completionEnd_apply_coe _ _

omit [CompleteSpace H] [CompleteSpace K] in
theorem completedSpatial_mul (a c : H →L[ℂ] H) (b d : K →L[ℂ] K) :
    completedSpatial (a*c) (b*d) = completedSpatial a b * completedSpatial c d := by
  simp only [completedSpatial, TensorProduct.mapL_mul, map_mul]

omit [CompleteSpace H] [CompleteSpace K] in
theorem completedSpatial_one : completedSpatial (1 : H →L[ℂ] H) (1 : K →L[ℂ] K) = 1 := by
  change completionEnd (TensorProduct.mapL (.id ℂ H) (.id ℂ K)) = 1
  rw [TensorProduct.mapL_id_id]
  exact map_one completionEnd

theorem mapL_inner_adjoint (a : H →L[ℂ] H) (b : K →L[ℂ] K) (x y : H ⊗[ℂ] K) :
    ⟪TensorProduct.mapL a b x, y⟫_ℂ = ⟪x, TensorProduct.mapL (star a) (star b) y⟫_ℂ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz]
  | tmul x z =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw => simp only [map_add, inner_add_right, hy, hw]
    | tmul y w =>
      simp only [TensorProduct.mapL_tmul, TensorProduct.inner_tmul]
      change ⟪a x, y⟫_ℂ * ⟪b z, w⟫_ℂ = ⟪x, a.adjoint y⟫_ℂ * ⟪z, b.adjoint w⟫_ℂ
      rw [a.adjoint_inner_right, b.adjoint_inner_right]

theorem completedSpatial_star (a : H →L[ℂ] H) (b : K →L[ℂ] K) :
    completedSpatial (star a) (star b) = star (completedSpatial a b) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x y =>
    simp only [completedSpatial_coe, Completion.inner_coe]
    simpa only [star_star] using mapL_inner_adjoint (star a) (star b) x y

omit [CompleteSpace H] [CompleteSpace K] in
theorem completedSpatial_sum_norm {I : Type*} [Fintype I]
    (a : I → H →L[ℂ] H) (b : I → K →L[ℂ] K) :
    ‖∑ i, completedSpatial (a i) (b i)‖ = ‖spatialSum a b‖ := by
  simp only [completedSpatial, ← map_sum, completionEnd_norm, spatialSum]

end SynchronousBinary.GrowthAnalysis
