import SynchronousBinary.Matrix.Estimates.NormalizedTraceEstimates

/-! Scaling a positive POVM component and rounding it to a genuine projection. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma positive_real_smul {A : CMatrix d} (hA : 0 ≤ A) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (s:ℂ) • A :=
  (hA.posSemidef.smul (Complex.nonneg_iff.mpr ⟨hs,by simp⟩)).nonneg

lemma scaled_pair_projection_error (r : ℕ) {A B : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (s : ℝ) (hs : 0<s) :
    rectHSNorm r (matrixHalfProjection ((s:ℂ) • A)-(s:ℂ) • A) ≤
      2*s^2*(rectHSNorm r (A+B-((s⁻¹:ℝ):ℂ) • (1 : CMatrix d))+rectHSNorm r (A*B)) := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hc : (s:ℂ)^2*((s⁻¹:ℝ):ℂ)=(s:ℂ) := by simp [pow_two,hs']
  have he : ((s:ℂ) • A)*((s:ℂ) • A)-(s:ℂ) • A =
      (s:ℂ)^2 • (A*A-((s⁻¹:ℝ):ℂ) • A) := by
    rw [smul_sub,smul_smul,hc,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  have h := positive_matrix_projection_rounding r (positive_real_smul hA hs.le)
  rw [he,rectHSNorm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at h
  have he' := positive_pair_idempotency_error r hA hA1 ((s⁻¹:ℝ):ℂ) (B := B)
  nlinarith [mul_le_mul_of_nonneg_left he' (sq_nonneg s)]

lemma scaled_positive_contraction_hs (hd : 0<d) {A : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    rectHSNorm d ((s:ℂ) • A) ≤ s := by
  rw [rectHSNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (positive_contraction_normalized_hs_le_one hd hA hA1) hs

lemma scaled_matrix_moments {I : Type*} (A : I → CMatrix d) (s : ℝ) (i j : I) :
    matrixMoments (fun k => (s:ℂ) • A k) i j=s^2*matrixMoments A i j := by
  simp only [matrixMoments,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  ring

end SynchronousBinary.MatrixAnalysis
