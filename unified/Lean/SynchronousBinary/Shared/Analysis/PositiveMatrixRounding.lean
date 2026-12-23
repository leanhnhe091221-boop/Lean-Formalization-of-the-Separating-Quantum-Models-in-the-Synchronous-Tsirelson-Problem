import SynchronousBinary.Shared.Projections.POVMMomentBounds
import SynchronousBinary.Matrix.Spectral.MatrixSpectralNormBounds

/-! Projection rounding for arbitrary positive matrices and the quantitative POVM recovery estimates. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma positive_half_step_error {s : ℝ} (hs : 0 ≤ s) :
    |spectralStep (1/2) s-s| ≤ 2*|s*s-s| := by
  by_cases h : s ≤ 1
  · have he := half_step_abs_error hs h
    have hh : s*s-s ≤ 0 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr h)]
    simpa only [abs_of_nonpos hh,neg_sub] using he
  · have h1 : 1 ≤ s := le_of_lt (lt_of_not_ge h)
    have hcut : (1/2 : ℝ) ≤ s := by linarith
    simp only [spectralStep,if_pos hcut,abs_of_nonpos (by linarith : 1-s ≤ 0),
      abs_of_nonneg (by nlinarith [sq_nonneg (s-1)] : 0 ≤ s*s-s)]
    nlinarith [sq_nonneg (s-1)]

lemma positive_matrix_projection_rounding (r : ℕ) {A : CMatrix d} (hA : 0 ≤ A) :
    rectHSNorm r (matrixHalfProjection A-A) ≤ 2*rectHSNorm r (A*A-A) := by
  have h := rectHSNorm_cfc_le_of_pointwise r hA.isSelfAdjoint.isHermitian
    (fun s => spectralStep (1/2) s-s) (fun s => s*s-s) 2 (by norm_num) (fun i =>
      positive_half_step_error (spectrum_nonneg_of_nonneg hA
        (hA.isSelfAdjoint.isHermitian.eigenvalues_mem_spectrum_real i)))
  have hid := cfc_id' ℝ A hA.isSelfAdjoint
  have hf : cfc (fun s : ℝ => spectralStep (1/2) s-s) A=matrixHalfProjection A-A := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),hid]
    rfl
  have hg : cfc (fun s : ℝ => s*s-s) A=A*A-A := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),hid]
  rwa [hf,hg] at h

lemma positive_contraction_square_le {A : CMatrix d} (hA : 0 ≤ A) (hA1 : A ≤ 1) : A*A ≤ A := by
  have h : cfc (fun s : ℝ => s*s) A ≤ cfc (fun s : ℝ => s) A := by
    apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
    intro s hs
    have h0 := spectrum_nonneg_of_nonneg hA hs
    have h1 := (CFC.le_one_iff (R := ℝ) A hA.isSelfAdjoint).mp hA1 s hs
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  rwa [cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint] at h

lemma positive_contractions_product_hs_sq (r : ℕ) {A B : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    rectHSNorm r (A*B)^2 ≤ (A*B).trace.re/r := by
  have hconj := real_trace_mono (star_left_conjugate_le_conjugate (positive_contraction_square_le hA hA1) B)
  have hp := (Complex.nonneg_iff.mp (matrix_positive_trace_product hA
    (sub_nonneg.mpr (positive_contraction_square_le hB hB1)))).1
  have he : star (A*B)*(A*B)=B*(A*A)*B := by
    simp only [star_mul,hA.isSelfAdjoint.star_eq,hB.isSelfAdjoint.star_eq,Matrix.mul_assoc]
  rw [hB.isSelfAdjoint.star_eq] at hconj
  rw [Matrix.trace_mul_cycle B A B] at hconj
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at hp
  rw [rectHSNorm_sq_trace_div,he]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
  rw [Matrix.trace_mul_comm (B*B) A] at hconj
  linarith

lemma positive_pair_idempotency_error (r : ℕ) {A B : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (c : ℂ) :
    rectHSNorm r (A*A-c • A) ≤
      rectHSNorm r (A+B-c • (1 : CMatrix d))+rectHSNorm r (A*B) := by
  have he : A*A-c • A=A*(A+B-c • (1 : CMatrix d))-A*B := by
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
    abel
  rw [he]
  have hsub : rectHSNorm r (A*(A+B-c • (1 : CMatrix d))-A*B) ≤
      rectHSNorm r (A*(A+B-c • (1 : CMatrix d)))+rectHSNorm r (A*B) := by
    have hn : rectHSNorm r (-(A*B))=rectHSNorm r (A*B) := by
      simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using rectHSNorm_smul r (-1) (A*B)
    simpa only [sub_eq_add_neg,hn] using
      rectHSNorm_add_le r (A*(A+B-c • (1 : CMatrix d))) (-(A*B))
  exact hsub.trans (add_le_add
    (rectHSNorm_mul_positive_contraction_left r hA hA1 _) le_rfl)

end SynchronousBinary.MatrixAnalysis
