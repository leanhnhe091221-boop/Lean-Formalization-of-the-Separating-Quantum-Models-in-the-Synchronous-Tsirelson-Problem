import SynchronousBinary.Four.Growth.GrowthDensityModels
import SynchronousBinary.Shared.Projections.ProjectionSpectralCoarea
import SynchronousBinary.Shared.Projections.ProjectionCompressionRounding

/-! Spectral compression and rounding of the almost central density models. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open MeasureTheory Matrix QuantumMatrices
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable def roundedSpectralProjection {d : ℕ} (D P : CMatrix d) (s : ℝ) : CMatrix d :=
  matrixHalfProjection (matrixSquareSpectralCut D s*P*matrixSquareSpectralCut D s)

theorem roundedSpectralProjection_spec {d : ℕ} {D P : CMatrix d}
    (hD : Matrix.IsHermitian D) (hP : IsStarProjection P) (s : ℝ) :
    IsStarProjection (roundedSpectralProjection D P s) ∧
    roundedSpectralProjection D P s ≤ matrixSquareSpectralCut D s ∧
    rectHSNorm 1 (P*matrixSquareSpectralCut D s-roundedSpectralProjection D P s)^2 ≤
      rectHSNorm 1 (matrixSquareSpectralCut D s*P-P*matrixSquareSpectralCut D s)^2 := by
  have hE := matrixSquareSpectralCut_isStarProjection hD s
  have hF := matrixHalfProjection_isStarProjection
    (matrixSquareSpectralCut D s*P*matrixSquareSpectralCut D s)
  exact ⟨hF,(hF.le_iff_mul_eq_left hE).mpr (rounded_compression_supported hE hP),
    rounded_compression_commutator_error hE hP⟩

theorem weighted_projection_spectral_coarea_lt {d : ℕ} {J : Type*} [Fintype J]
    (w : J → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k=1)
    (D : J → CMatrix d) (hD : ∀ k, Matrix.IsHermitian (D k))
    (hn : ∀ k, rectHSNorm 1 (D k)=1) (P : CMatrix d) (hP : IsStarProjection P)
    (ε : ℝ) (hε : 0<ε)
    (hc : ∑ k, w k*rectHSNorm 1 (P*D k-D k*P)^2 < 8*ε) :
    ∑ k, w k*(∫ s, rectHSNorm 1
      (matrixSquareSpectralCut (D k) s*P-P*matrixSquareSpectralCut (D k) s)^2) <
        Real.sqrt (8*ε) := by
  have hcs := weighted_sum_sq_le w (fun k => rectHSNorm 1 (P*D k-D k*P)) hw hw1
  have hsqrt := Real.sq_sqrt (show 0 ≤ 8*ε by positivity)
  have hpos := Real.sqrt_nonneg (8*ε)
  have hb : ∑ k, w k*rectHSNorm 1 (P*D k-D k*P) < Real.sqrt (8*ε) := by nlinarith
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => ?_) hb
  apply mul_le_mul_of_nonneg_left _ (hw k)
  have h := matrixSquareSpectralCut_projection_coarea (hD k) hP
  rwa [hn k,one_mul,rectHSNorm_sub_comm] at h

end SynchronousBinary.MatrixAnalysis
