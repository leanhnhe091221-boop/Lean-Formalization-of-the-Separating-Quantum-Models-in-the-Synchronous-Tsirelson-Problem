import SynchronousBinary.Matrix.Spectral.MatrixSquareSpectralLayerCake

/-! The spectral-cut commutator bound for actual projections. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open MeasureTheory Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

private lemma reflection_sq {R : Type*} [Ring R] (p : R) (hp : p*p=p) :
    (p+p-1)*(p+p-1)=1 := by
  calc
    _ = 4*(p*p)-4*p+1 := by noncomm_ring
    _ = 1 := by rw [hp]; noncomm_ring

theorem matrixSquareSpectralCut_projection_coarea {D P : CMatrix d}
    (hD : Matrix.IsHermitian D) (hP : IsStarProjection P) :
    (∫ s, rectHSNorm 1 (matrixSquareSpectralCut D s*P-P*matrixSquareSpectralCut D s)^2) ≤
      rectHSNorm 1 D * rectHSNorm 1 (D*P-P*D) := by
  have hself : star (P+P-1)=P+P-1 := by
    simp only [star_sub,star_add,star_one,hP.isSelfAdjoint.star_eq]
  let U : UnitaryMatrix d := ⟨P+P-1,by
    constructor <;> change _ = 1 <;> rw [hself] <;>
      exact reflection_sq P hP.isIdempotentElem.eq⟩
  have hcomm (X : CMatrix d) : X*U.val-U.val*X = (2:ℂ)•(X*P-P*X) := by
    change X*(P+P-1)-(P+P-1)*X = _
    rw [two_smul ℂ (X*P-P*X)]
    noncomm_ring
  have hnorm (X : CMatrix d) : rectHSNorm 1 (X*U.val-U.val*X) = 2*rectHSNorm 1 (X*P-P*X) := by
    rw [hcomm,rectHSNorm_smul]
    norm_num
  have h := matrixSquareSpectralCut_unitary_coarea hD U
  simp_rw [hnorm,mul_pow] at h
  rw [integral_const_mul] at h
  simp only [show (2:ℝ)^2=4 by norm_num] at h
  nlinarith

end SynchronousBinary.MatrixAnalysis
