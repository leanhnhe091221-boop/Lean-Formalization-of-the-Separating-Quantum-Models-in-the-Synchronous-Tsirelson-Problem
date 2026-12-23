import SynchronousBinary.Shared.Projections.EffectNormalizerScalar
import SynchronousBinary.Matrix.Spectral.MatrixSpectralNormBounds

/-! Functional-calculus normalization and quantitative bounds for a positive matrix sum. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

def matrixEffectNormalizer (S : CMatrix d) : CMatrix d := cfc effectNormalizer S

def matrixClippedSum (S : CMatrix d) : CMatrix d := cfc (fun s : ℝ => min s 1) S

lemma matrixEffectNormalizer_bounds (S : CMatrix d) :
    0 ≤ matrixEffectNormalizer S ∧ matrixEffectNormalizer S ≤ 1 :=
  ⟨cfc_nonneg (fun s _ => (effectNormalizer_bounds s).1),
    cfc_le_one effectNormalizer S (fun s _ => (effectNormalizer_bounds s).2)⟩

lemma matrixClippedSum_bounds {S : CMatrix d} (hS : 0 ≤ S) :
    0 ≤ matrixClippedSum S ∧ matrixClippedSum S ≤ 1 :=
  ⟨cfc_nonneg (fun s hs => le_min (spectrum_nonneg_of_nonneg hS hs) zero_le_one),
    cfc_le_one _ S (fun s _ => min_le_right _ _)⟩

lemma matrixEffectNormalizer_sandwich {S : CMatrix d} (hS : 0 ≤ S) :
    matrixEffectNormalizer S*S*matrixEffectNormalizer S=matrixClippedSum S := by
  have hid : cfc (fun s : ℝ => s) S=S := cfc_id' ℝ S hS.isSelfAdjoint
  have he : cfc (fun s : ℝ => effectNormalizer s*s*effectNormalizer s) S =
      matrixEffectNormalizer S*S*matrixEffectNormalizer S := by
    rw [cfc_mul _ _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _),
      cfc_mul _ _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _),hid]
    rfl
  rw [← he,matrixClippedSum]
  apply cfc_congr
  intro s hs
  exact effectNormalizer_sandwich (spectrum_nonneg_of_nonneg hS hs)

lemma matrixEffectNormalizer_error (r : ℕ) {S : CMatrix d} (hS : 0 ≤ S) :
    2*rectHSNorm r (matrixEffectNormalizer S-1) ≤ rectHSNorm r (S-1) := by
  have h := rectHSNorm_cfc_le_of_pointwise r hS.isSelfAdjoint.isHermitian
    (fun s => effectNormalizer s-1) (fun s => s-1) (1/2) (by norm_num) (fun i => by
      have hi := effectNormalizer_error (spectrum_nonneg_of_nonneg hS (hS.isSelfAdjoint.isHermitian.eigenvalues_mem_spectrum_real i))
      linarith)
  have hf : cfc (fun s : ℝ => effectNormalizer s-1) S = matrixEffectNormalizer S-1 := by
    rw [cfc_sub _ _ S (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),cfc_const_one ℝ S]
    rfl
  have hg : cfc (fun s : ℝ => s-1) S=S-1 := by
    rw [cfc_sub _ _ S (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ S,cfc_id' ℝ S hS.isSelfAdjoint]
  rw [hf,hg] at h
  linarith

lemma matrixClippedSum_residual_error (r : ℕ) {S : CMatrix d} (hS : 0 ≤ S) :
    rectHSNorm r (1-matrixClippedSum S) ≤ rectHSNorm r (S-1) := by
  have h := rectHSNorm_cfc_le_of_pointwise r hS.isSelfAdjoint.isHermitian
    (fun s => 1-min s 1) (fun s => s-1) 1 zero_le_one (fun i => by
      simpa only [one_mul] using (effectNormalizer_residual
        (spectrum_nonneg_of_nonneg hS (hS.isSelfAdjoint.isHermitian.eigenvalues_mem_spectrum_real i))).2)
  have hf : cfc (fun s : ℝ => 1-min s 1) S=1-matrixClippedSum S := by
    rw [cfc_sub _ _ S (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),cfc_const_one ℝ S]
    rfl
  have hg : cfc (fun s : ℝ => s-1) S=S-1 := by
    rw [cfc_sub _ _ S (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ S,cfc_id' ℝ S hS.isSelfAdjoint]
  rwa [hf,hg,one_mul] at h

end SynchronousBinary.MatrixAnalysis
