import SynchronousBinary.Shared.Correlations.DensityMoments
import SynchronousBinary.Shared.Projections.ProjectionDensityBounds

/-! Replace the left action by the right action with error controlled by synchrony. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.QuantumMatrices
open GrowthAnalysis MatrixAnalysis
open scoped TensorProduct InnerProductSpace

lemma projection_unit_vector_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) (hP : P.IsSymmetricProjection) (x : H) (hx : ‖x‖ = 1) : ‖P x‖ ≤ 1 := by
  have hs := projection_norm_sq P hP x
  have hi := re_inner_le_norm (𝕜 := ℂ) (P x) x
  change (inner ℂ (P x) x).re ≤ ‖P x‖*‖x‖ at hi
  rw [hx, mul_one] at hi
  nlinarith [norm_nonneg (P x)]

lemma symmetric_pair_moment_error_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C : H →L[ℂ] H) (hA : A.IsSymmetric) (hC : C.IsSymmetric)
    (hB : B.IsSymmetricProjection) (x : H) (hx : ‖x‖ = 1) :
    |(inner ℂ ((A*B) x) x).re - (inner ℂ ((C*B) x) x).re| ≤ ‖A x-C x‖ := by
  have ha : inner ℂ ((A*B) x) x = inner ℂ (B x) (A x) := hA _ _
  have hc : inner ℂ ((C*B) x) x = inner ℂ (B x) (C x) := hC _ _
  rw [ha, hc, ← Complex.sub_re, ← inner_sub_right]
  calc
    |(inner ℂ (B x) (A x-C x)).re| ≤ ‖inner ℂ (B x) (A x-C x)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖B x‖*‖A x-C x‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ 1*‖A x-C x‖ := mul_le_mul_of_nonneg_right (projection_unit_vector_norm_le B hB x hx) (norm_nonneg _)
    _ = _ := one_mul _

theorem density_pair_moment_error_le {d e : ℕ} (ψ : BipartiteSpace d e) (hψ : ‖ψ‖ = 1)
    (P : LocalSpace d →L[ℂ] LocalSpace d) (R S : LocalSpace e →L[ℂ] LocalSpace e)
    (hP : IsStarProjection P) (hR : IsStarProjection R) (hS : IsStarProjection S) :
    |(localMatrix R * localMatrix S * (densityRoot ψ * densityRoot ψ)).trace.re -
      (inner ℂ (TensorProduct.mapL P S ψ) ψ).re| ≤
        ‖TensorProduct.mapL P 1 ψ-TensorProduct.mapL 1 R ψ‖ := by
  rw [densityRoot_product_moment_re]
  have h := symmetric_pair_moment_error_le (TensorProduct.mapL (1 : LocalSpace d →L[ℂ] LocalSpace d) R)
    (TensorProduct.mapL (1 : LocalSpace d →L[ℂ] LocalSpace d) S)
    (TensorProduct.mapL P (1 : LocalSpace e →L[ℂ] LocalSpace e))
    (tensor_projection_isSymmetricProjection 1 R (.one _) hR).isSymmetric
    (tensor_projection_isSymmetricProjection P 1 hP (.one _)).isSymmetric
    (tensor_projection_isSymmetricProjection 1 S (.one _) hS) ψ hψ
  simpa only [← TensorProduct.mapL_mul, one_mul, mul_one, norm_sub_rev] using h

end SynchronousBinary.QuantumMatrices
