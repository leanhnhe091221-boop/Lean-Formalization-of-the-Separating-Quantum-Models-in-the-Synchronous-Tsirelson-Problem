import SynchronousBinary.Shared.Correlations.ReducedDensityMatrix

/-! The reduced density represents the moments of the actual tensor vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.QuantumMatrices
open GrowthAnalysis MatrixAnalysis Matrix
open scoped TensorProduct MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem tensorStateMatrix_inner {d e : ℕ} (ξ ζ : BipartiteSpace d e) :
    inner ℂ ξ ζ = ∑ j, ∑ i, tensorStateMatrix d e ζ j i * star (tensorStateMatrix d e ξ j i) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin e) ℂ)
  rw [← b.repr.inner_map_map ξ ζ, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [Finset.sum_comm]
  rfl

theorem reducedDensity_bob_moment {d e : ℕ} (ψ : BipartiteSpace d e)
    (B : LocalSpace e →L[ℂ] LocalSpace e) :
    (localMatrix B * reducedDensity ψ).trace = inner ℂ ψ (B.lTensor (LocalSpace d) ψ) := by
  rw [tensorStateMatrix_inner, tensorStateMatrix_bob]
  simp only [reducedDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- For real moments, either inner-product orientation agrees with the density trace. -/
theorem reducedDensity_bob_moment_re {d e : ℕ} (ψ : BipartiteSpace d e)
    (B : LocalSpace e →L[ℂ] LocalSpace e) :
    (localMatrix B * reducedDensity ψ).trace.re =
      (inner ℂ (TensorProduct.mapL 1 B ψ) ψ).re := by
  rw [reducedDensity_bob_moment, ContinuousLinearMap.lTensor_eq_mapL]
  exact inner_re_symm (𝕜 := ℂ) ψ (TensorProduct.mapL 1 B ψ)

theorem densityRoot_product_moment_re {d e : ℕ} (ψ : BipartiteSpace d e)
    (B C : LocalSpace e →L[ℂ] LocalSpace e) :
    (localMatrix B * localMatrix C * (densityRoot ψ * densityRoot ψ)).trace.re =
      (inner ℂ (TensorProduct.mapL 1 (B*C) ψ) ψ).re := by
  rw [densityRoot_sq, ← localMatrix_mul, reducedDensity_bob_moment_re]

end SynchronousBinary.QuantumMatrices
