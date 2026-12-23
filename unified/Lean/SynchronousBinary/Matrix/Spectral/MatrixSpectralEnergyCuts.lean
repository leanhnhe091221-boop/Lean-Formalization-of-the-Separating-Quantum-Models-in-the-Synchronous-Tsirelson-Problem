/- Remaining energy and trace lemmas adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/MatrixSpectralCut.lean -/
import SynchronousBinary.Matrix.Spectral.MatrixSpectralEnergy
import SynchronousBinary.Matrix.Projections.MatrixProjectionDistance

namespace SynchronousBinary.MatrixAnalysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d h : Nat} {X : CMatrix d}

noncomputable def matrixEigenbasisTuple (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) : Fin h → UnitaryMatrix d :=
  fun r => hX.eigenvectorUnitary⁻¹ * U r * hX.eigenvectorUnitary

theorem matrixCoordinateEnergy_cfc (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) (f : ℝ → ℝ) :
    matrixCoordinateEnergy U (cfc f X) =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (f (hX.eigenvalues j) - f (hX.eigenvalues i)) ^ 2 := by
  rw [matrix_cfc_conjugate hX f]
  have he := matrixCoordinateEnergy_conjugate hX.eigenvectorUnitary⁻¹ U
    (matrixUnitaryConjugation hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ))))
  simp only [inv_inv, matrixUnitaryConjugation_inv] at he
  exact he.symm.trans (matrixCoordinateEnergy_diagonal _ _)

theorem matrixCoordinateEnergy_spectral (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) :
    matrixCoordinateEnergy U X =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (hX.eigenvalues j - hX.eigenvalues i) ^ 2 := by
  have he : cfc (fun t : ℝ => t) X = X := cfc_id ℝ X
  simpa only [he] using matrixCoordinateEnergy_cfc hX U (fun t => t)

theorem matrixSpectralCut_energy (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) (s : ℝ) :
    matrixCoordinateEnergy U (matrixSpectralCut X s) =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (spectralStep s (hX.eigenvalues j) - spectralStep s (hX.eigenvalues i)) ^ 2 :=
  matrixCoordinateEnergy_cfc hX U _

theorem matrixSpectralCut_trace (hX : Matrix.IsHermitian X) (s : ℝ) :
    (normalizedTrace (matrixSpectralCut X s)).re = (∑ i, spectralStep s (hX.eigenvalues i)) / d := by
  rw [matrixSpectralCut_eq_conjugate hX]
  change (normalizedTrace (matrixUnitaryConjugation hX.eigenvectorUnitary
    (Matrix.diagonal (fun i => (spectralStep s (hX.eigenvalues i) : ℂ))))).re = _
  rw [matrixUnitaryConjugation_trace, normalizedTrace_diagonal_real]

theorem normalizedTrace_eq_eigenvalue_sum (hX : Matrix.IsHermitian X) :
    (normalizedTrace X).re = (∑ i, hX.eigenvalues i) / d := by
  have he : X = matrixUnitaryConjugation hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := hX.spectral_theorem
  calc
    _ = (normalizedTrace (matrixUnitaryConjugation hX.eigenvectorUnitary
        (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))))).re := congrArg (fun A => (normalizedTrace A).re) he
    _ = _ := by rw [matrixUnitaryConjugation_trace, normalizedTrace_diagonal_real]

end SynchronousBinary.MatrixAnalysis
