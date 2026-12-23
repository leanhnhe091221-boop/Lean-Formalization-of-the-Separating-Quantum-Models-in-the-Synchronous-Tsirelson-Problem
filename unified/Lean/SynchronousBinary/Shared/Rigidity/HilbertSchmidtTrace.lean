import SynchronousBinary.Shared.Projections.ProjectionCompressionRounding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Hilbert–Schmidt trace pairing and real polarization for actual matrices. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix WithLp
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def matrixHSVector {d : ℕ} (A : CMatrix d) : EuclideanSpace ℂ (Fin d × Fin d) :=
  toLp 2 (fun ij => A ij.1 ij.2)

lemma matrixHSVector_norm {d : ℕ} (A : CMatrix d) : ‖matrixHSVector A‖ = rectHSNorm 1 A := by
  have hs : rectHSNorm 1 A^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
    simpa only [Nat.cast_one,div_one] using rectHSNorm_sq 1 A
  simp only [matrixHSVector,EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  rw [← hs,Real.sqrt_sq (rectHSNorm_nonneg 1 A)]

lemma matrixHSVector_inner {d : ℕ} (A B : CMatrix d) :
    inner ℂ (matrixHSVector A) (matrixHSVector B) = (star A*B).trace := by
  simp only [matrixHSVector,EuclideanSpace.inner_toLp_toLp,dotProduct,Fintype.sum_prod_type,
    Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma real_trace_star_mul_le {d : ℕ} (A B : CMatrix d) :
    |(star A*B).trace.re| ≤ rectHSNorm 1 A*rectHSNorm 1 B := by
  rw [← matrixHSVector_inner]
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [matrixHSVector_norm] using norm_inner_le_norm (𝕜:=ℂ) (matrixHSVector A) (matrixHSVector B))

lemma matrixHSVector_add {d : ℕ} (A B : CMatrix d) : matrixHSVector (A+B)=matrixHSVector A+matrixHSVector B := rfl
lemma matrixHSVector_sub {d : ℕ} (A B : CMatrix d) : matrixHSVector (A-B)=matrixHSVector A-matrixHSVector B := rfl

lemma real_trace_polarization {d : ℕ} (A B : CMatrix d) :
    4*(star A*B).trace.re = rectHSNorm 1 (A+B)^2-rectHSNorm 1 (A-B)^2 := by
  have ha := norm_add_sq (𝕜:=ℂ) (matrixHSVector A) (matrixHSVector B)
  have hs := norm_sub_sq (𝕜:=ℂ) (matrixHSVector A) (matrixHSVector B)
  rw [← matrixHSVector_add,matrixHSVector_norm,matrixHSVector_norm,matrixHSVector_norm,
    matrixHSVector_inner] at ha
  rw [← matrixHSVector_sub,matrixHSVector_norm,matrixHSVector_norm,matrixHSVector_norm,
    matrixHSVector_inner] at hs
  change _ = _
  simp only [RCLike.re_eq_complex_re] at ha hs
  linarith
end SynchronousBinary.MatrixAnalysis
