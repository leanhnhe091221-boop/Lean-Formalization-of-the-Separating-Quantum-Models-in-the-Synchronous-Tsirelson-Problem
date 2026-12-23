import SynchronousBinary.Matrix.Spectral.MatrixPositiveContractionBounds

/-! Scalar spectral bounds transferred to the matrix Hilbert–Schmidt norm. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma rectHSNorm_cfc_sq (r : ℕ) {A : CMatrix d} (hA : Matrix.IsHermitian A) (f : ℝ → ℝ) :
    rectHSNorm r (cfc f A)^2=(∑ i, (f (hA.eigenvalues i))^2)/r := by
  rw [hA.cfc_eq]
  change rectHSNorm r (hA.eigenvectorUnitary.val*Matrix.diagonal (fun i => (f (hA.eigenvalues i):ℂ))*
    hA.eigenvectorUnitary⁻¹.val)^2=_
  rw [rectHSNorm_two_unitaries,rectHSNorm_sq]
  simp [Matrix.diagonal_apply,apply_ite,Complex.norm_real,Real.norm_eq_abs]

lemma rectHSNorm_cfc_le_of_pointwise (r : ℕ) {A : CMatrix d} (hA : Matrix.IsHermitian A)
    (f g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |f (hA.eigenvalues i)| ≤ C*|g (hA.eigenvalues i)|) :
    rectHSNorm r (cfc f A) ≤ C*rectHSNorm r (cfc g A) := by
  have hs : rectHSNorm r (cfc f A)^2 ≤ C^2*rectHSNorm r (cfc g A)^2 := by
    rw [rectHSNorm_cfc_sq r hA f,rectHSNorm_cfc_sq r hA g,← mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_self_le_mul_self (abs_nonneg _) (h i)
    simpa only [← pow_two,mul_pow,sq_abs] using hi
  nlinarith [rectHSNorm_nonneg r (cfc f A),rectHSNorm_nonneg r (cfc g A),
    mul_nonneg hC (rectHSNorm_nonneg r (cfc g A))]

end SynchronousBinary.MatrixAnalysis
