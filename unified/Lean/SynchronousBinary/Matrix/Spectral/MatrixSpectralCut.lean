/- Selected spectral-cut lemmas adapted from the pinned reference repository;
   coordinate-energy dependencies are not needed here. -/
import SynchronousBinary.Matrix.Spectral.MatrixIntertwinerSpectral
import SynchronousBinary.Shared.Projections.SpectralStepCoarea
import Mathlib.Analysis.Matrix.Order
namespace SynchronousBinary.MatrixAnalysis
open scoped Matrix.Norms.L2Operator
variable {d : Nat} {X : CMatrix d}
noncomputable def matrixSpectralCut (X : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (spectralStep s) X

theorem matrix_cfc_conjugate (hX : Matrix.IsHermitian X) (f : ℝ → ℝ) :
    cfc f X = (Unitary.conjStarAlgAut ℂ (CMatrix d) hX.eigenvectorUnitary)
      (Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ))) := by
  rw [hX.cfc_eq]
  rfl

theorem matrixSpectralCut_eq_conjugate (hX : Matrix.IsHermitian X) (s : ℝ) :
    matrixSpectralCut X s = (Unitary.conjStarAlgAut ℂ (CMatrix d) hX.eigenvectorUnitary)
      (Matrix.diagonal (fun i => (spectralStep s (hX.eigenvalues i) : ℂ))) :=
  matrix_cfc_conjugate hX _

theorem matrix_diagonal_spectralStep_projection (e : Fin d → ℝ) (s : ℝ) :
    IsStarProjection (Matrix.diagonal (fun i => (spectralStep s (e i) : ℂ))) := by
  rw [isStarProjection_iff']
  constructor
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [← pow_two, ← Complex.ofReal_pow, spectralStep_sq]
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp

theorem matrixSpectralCut_isStarProjection (hX : Matrix.IsHermitian X) (s : ℝ) :
    IsStarProjection (matrixSpectralCut X s) := by
  rw [matrixSpectralCut_eq_conjugate hX]
  exact (matrix_diagonal_spectralStep_projection hX.eigenvalues s).map
    (Unitary.conjStarAlgAut ℂ (CMatrix d) hX.eigenvectorUnitary)


end SynchronousBinary.MatrixAnalysis
