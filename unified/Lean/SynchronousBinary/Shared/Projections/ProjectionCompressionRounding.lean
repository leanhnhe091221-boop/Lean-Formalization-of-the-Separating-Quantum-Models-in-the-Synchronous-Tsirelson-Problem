import SynchronousBinary.Matrix.Spectral.MatrixHalfSpectralCut
import SynchronousBinary.Matrix.Analysis.MatrixExactIntertwiner
import Mathlib.Analysis.CStarAlgebra.Projection

/-! Round a compressed projection inside its supporting spectral subspace. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma real_trace_mono {A B : CMatrix d} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have ht := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).trace_nonneg
  have hr := (Complex.nonneg_iff.mp ht).1
  simpa only [Matrix.trace_sub,Complex.sub_re,sub_nonneg] using hr

lemma rectHSNorm_sq_trace (A : CMatrix d) : rectHSNorm 1 A^2 = (star A*A).trace.re := by
  rw [Matrix.star_eq_conjTranspose,rectangular_trace_gram,Complex.ofReal_re,
    rectHSNorm_sq,Nat.cast_one,div_one]

lemma compressed_projection_bounds {E P : CMatrix d} (hE : IsStarProjection E)
    (hP : IsStarProjection P) : 0 ≤ E*P*E ∧ E*P*E ≤ 1 := by
  refine ⟨hE.isSelfAdjoint.conjugate_nonneg hP.nonneg, ?_⟩
  have h := hE.isSelfAdjoint.conjugate_le_conjugate hP.le_one
  simp only [Matrix.mul_one,hE.isIdempotentElem.eq] at h
  exact h.trans hE.le_one

lemma matrixHalfProjection_supported {A E : CMatrix d} (hA : Matrix.IsHermitian A)
    (hAE : A*E=A) : matrixHalfProjection A*E = matrixHalfProjection A := by
  have hzero : A*(1-E) = (1-E)*(0 : CMatrix d) := by
    rw [Matrix.mul_sub,Matrix.mul_one,hAE,sub_self,Matrix.mul_zero]
  have h := matrix_cfc_intertwine hA (Matrix.isHermitian_zero) (spectralStep (1/2)) (1-E) hzero
  have hz : cfc (spectralStep (1/2)) (0 : CMatrix d) = 0 := by
    rw [cfc_apply_zero]
    norm_num [spectralStep]
  rw [hz,Matrix.mul_zero] at h
  change matrixHalfProjection A*(1-E)=0 at h
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h
  exact h.symm

lemma rounded_compression_supported {E P : CMatrix d} (hE : IsStarProjection E)
    (hP : IsStarProjection P) : matrixHalfProjection (E*P*E)*E = matrixHalfProjection (E*P*E) := by
  apply matrixHalfProjection_supported (compressed_projection_bounds hE hP).1.isSelfAdjoint.isHermitian
  rw [Matrix.mul_assoc (E*P),hE.isIdempotentElem.eq]

/-- The rounded projection approximates the compressed action, not the original
projection on the orthogonal complement of the compression space. -/
theorem rounded_compression_error {E P : CMatrix d} (hE : IsStarProjection E)
    (hP : IsStarProjection P) :
    rectHSNorm 1 (P*E-matrixHalfProjection (E*P*E))^2 ≤
      2*((E*P*E-E*P*E*(E*P*E)).trace.re) := by
  let A := E*P*E
  let F := matrixHalfProjection A
  have hF : IsStarProjection F := matrixHalfProjection_isStarProjection A
  have hFE : F*E=F := rounded_compression_supported hE hP
  have hEF : E*F=F := by
    have h := congrArg star hFE
    simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq] using h
  have hA := compressed_projection_bounds hE hP
  have hb := real_trace_mono (matrixHalfProjection_order_bounds hA.1 hA.2).2.2
  have hp : (A*F).trace = (E*P*F).trace := by
    dsimp [A]
    rw [Matrix.mul_assoc (E*P),hEF]
  have hp' : (F*(P*E)).trace = (E*P*F).trace := by
    rw [Matrix.trace_mul_comm F,Matrix.mul_assoc P,hEF]
    rw [Matrix.trace_mul_comm (E*P),← Matrix.mul_assoc,hFE,Matrix.trace_mul_comm]
  change rectHSNorm 1 (P*E-F)^2 ≤ 2*(A-A*A).trace.re
  rw [rectHSNorm_sq_trace]
  simp only [star_sub,star_mul,hE.isSelfAdjoint.star_eq,hP.isSelfAdjoint.star_eq,
    hF.isSelfAdjoint.star_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  have hgram : E*P*(P*E)=A := by rw [Matrix.mul_assoc E,← Matrix.mul_assoc P,
    hP.isIdempotentElem.eq,← Matrix.mul_assoc]
  rw [hgram,hF.isIdempotentElem.eq,hp',← hp]
  change (A+F-(2:ℝ)•(A*F)).trace.re ≤ ( (2:ℝ)•(A-A*A)).trace.re at hb
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Complex.sub_re,
    Complex.add_re,Complex.smul_re,smul_eq_mul] at hb
  linarith

lemma compression_defect_commutator {E P : CMatrix d} (hE : IsStarProjection E)
    (hP : IsStarProjection P) :
    2*(E*P*E-E*P*E*(E*P*E)).trace.re = rectHSNorm 1 (E*P-P*E)^2 := by
  have hgram : star (E*P-P*E)*(E*P-P*E) =
      P*E*P+E*P*E-(P*E*P*E+E*P*E*P) := by
    simp only [star_sub,star_mul,hE.isSelfAdjoint.star_eq,hP.isSelfAdjoint.star_eq]
    calc
      _ = P*(E*E)*P+E*(P*P)*E-(P*E*P*E+E*P*E*P) := by noncomm_ring
      _ = _ := by rw [hE.isIdempotentElem.eq,hP.isIdempotentElem.eq]
  have hfirst : (P*E*P).trace = (E*P*E).trace := by
    rw [Matrix.trace_mul_cycle P E P,hP.isIdempotentElem.eq,
      Matrix.trace_mul_cycle E P E,hE.isIdempotentElem.eq,Matrix.trace_mul_comm]
  have hcross : (P*E*P*E).trace = (E*P*E*P).trace := by
    rw [Matrix.trace_mul_comm (P*E*P)]
    simp only [Matrix.mul_assoc]
  have hsquare : (E*P*E*(E*P*E)).trace = (E*P*E*P).trace := by
    have he : E*P*E*(E*P*E) = E*P*(E*E)*P*E := by noncomm_ring
    rw [he,hE.isIdempotentElem.eq,Matrix.trace_mul_comm (E*P*E*P)]
    simp only [← Matrix.mul_assoc,hE.isIdempotentElem.eq]
  rw [rectHSNorm_sq_trace,hgram]
  simp only [Matrix.trace_sub,Matrix.trace_add,hfirst,hcross,hsquare,Complex.sub_re,Complex.add_re]
  ring

theorem rounded_compression_commutator_error {E P : CMatrix d} (hE : IsStarProjection E)
    (hP : IsStarProjection P) :
    rectHSNorm 1 (P*E-matrixHalfProjection (E*P*E))^2 ≤ rectHSNorm 1 (E*P-P*E)^2 := by
  have h := rounded_compression_error hE hP
  rwa [compression_defect_commutator hE hP] at h

end SynchronousBinary.MatrixAnalysis
