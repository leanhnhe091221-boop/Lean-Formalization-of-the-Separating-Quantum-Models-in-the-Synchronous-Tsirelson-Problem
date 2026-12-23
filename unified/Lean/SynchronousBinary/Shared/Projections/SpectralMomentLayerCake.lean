import SynchronousBinary.Shared.Projections.ProjectionMomentError
import SynchronousBinary.Matrix.Spectral.MatrixSquareSpectralLayerCake

/-! Recover density second moments by integrating their spectral cuts. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma density_pair_polarization (P Q D : CMatrix d) (hP : IsSelfAdjoint P)
    (hD : IsSelfAdjoint D) :
    (P*Q*(D*D)).trace.re =
      (rectHSNorm 1 ((P+Q)*D)^2-rectHSNorm 1 ((P-Q)*D)^2)/4 := by
  have h := real_trace_polarization (P*D) (Q*D)
  rw [trace_pair_density P Q D hP hD,← Matrix.add_mul,← Matrix.sub_mul] at h
  linarith

lemma spectral_cut_pair_polarization {D : CMatrix d} (hD : Matrix.IsHermitian D)
    (P Q : CMatrix d) (hP : IsSelfAdjoint P) (s : ℝ) :
    (P*Q*matrixSquareSpectralCut D s).trace.re =
      (rectHSNorm 1 ((P+Q)*matrixSquareSpectralCut D s)^2-
        rectHSNorm 1 ((P-Q)*matrixSquareSpectralCut D s)^2)/4 := by
  have hE := matrixSquareSpectralCut_isStarProjection hD s
  simpa only [hE.isIdempotentElem.eq] using density_pair_polarization P Q _ hP hE.isSelfAdjoint

theorem spectral_cut_pair_integrable {D : CMatrix d} (hD : Matrix.IsHermitian D)
    (P Q : CMatrix d) (hP : IsSelfAdjoint P) :
    IntegrableOn (fun s => (P*Q*matrixSquareSpectralCut D s).trace.re) (Set.Ioi (0:ℝ)) := by
  have h := ((matrixSquareSpectralCut_weighted_integrableOn hD (P+Q)).sub
    (matrixSquareSpectralCut_weighted_integrableOn hD (P-Q))).div_const 4
  simpa only [spectral_cut_pair_polarization hD P Q hP,Pi.sub_apply,IntegrableOn] using h

theorem spectral_cut_pair_integral {D : CMatrix d} (hD : Matrix.IsHermitian D)
    (P Q : CMatrix d) (hP : IsSelfAdjoint P) :
    (∫ s in Set.Ioi (0:ℝ), (P*Q*matrixSquareSpectralCut D s).trace.re) =
      (P*Q*(D*D)).trace.re := by
  simp_rw [spectral_cut_pair_polarization hD P Q hP]
  rw [integral_div,integral_sub (matrixSquareSpectralCut_weighted_integrableOn hD (P+Q))
    (matrixSquareSpectralCut_weighted_integrableOn hD (P-Q)),
    matrixSquareSpectralCut_weighted_integral hD (P+Q),matrixSquareSpectralCut_weighted_integral hD (P-Q)]
  exact (density_pair_polarization P Q D hP hD.isSelfAdjoint).symm

lemma spectral_cut_mass_integrable {D : CMatrix d} (hD : Matrix.IsHermitian D) :
    IntegrableOn (fun s => rectHSNorm 1 (matrixSquareSpectralCut D s)^2) (Set.Ioi (0:ℝ)) := by
  simpa only [Matrix.one_mul] using matrixSquareSpectralCut_weighted_integrableOn hD (1:CMatrix d)

end SynchronousBinary.MatrixAnalysis
