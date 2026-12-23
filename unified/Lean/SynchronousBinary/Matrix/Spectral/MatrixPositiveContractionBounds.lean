import SynchronousBinary.Shared.Projections.ProjectionMomentError

/-! Multiplication by positive contractions contracts every fixed-normalization matrix 2-norm. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma rectHSNorm_sq_trace_div (r : ℕ) (X : CMatrix d) :
    rectHSNorm r X^2=(star X*X).trace.re/r := by
  rw [Matrix.star_eq_conjTranspose,rectangular_trace_gram,Complex.ofReal_re,rectHSNorm_sq]

lemma positive_contraction_gram_le_one {A : CMatrix d} (hA : 0 ≤ A) (hA1 : A ≤ 1) :
    star A*A ≤ 1 := by
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg A hA).mpr hA1
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg (star A*A) (star_mul_self_nonneg A)).mp
  rw [CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg A]

lemma rectHSNorm_mul_positive_contraction_left (r : ℕ) {A : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (X : CMatrix d) : rectHSNorm r (A*X) ≤ rectHSNorm r X := by
  have h := real_trace_mono (star_left_conjugate_le_conjugate (positive_contraction_gram_le_one hA hA1) X)
  have he : star (A*X)*(A*X)=star X*(star A*A)*X := by
    rw [star_mul]; simp only [Matrix.mul_assoc]
  have hsq : rectHSNorm r (A*X)^2 ≤ rectHSNorm r X^2 := by
    rw [rectHSNorm_sq_trace_div,rectHSNorm_sq_trace_div,he]
    exact div_le_div_of_nonneg_right (by simpa only [Matrix.mul_one] using h) (Nat.cast_nonneg r)
  nlinarith [rectHSNorm_nonneg r (A*X),rectHSNorm_nonneg r X]

lemma rectHSNorm_mul_positive_contraction_right (r : ℕ) {A : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (X : CMatrix d) : rectHSNorm r (X*A) ≤ rectHSNorm r X := by
  have h := rectHSNorm_mul_positive_contraction_left r hA hA1 Xᴴ
  rw [← rectHSNorm_conjTranspose r (X*A),Matrix.conjTranspose_mul,hA.isSelfAdjoint.isHermitian.eq,
    ← rectHSNorm_conjTranspose r X]
  exact h

lemma rectHSNorm_sandwich_error (r : ℕ) {A B : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (hB1 : B ≤ 1) :
    rectHSNorm r (B*A*B-A) ≤ 2*rectHSNorm r (B-1) := by
  have he : B*A*B-A = (B-1)*A*B+A*(B-1) := by noncomm_ring
  rw [he]
  have hfirst : rectHSNorm r ((B-1)*A*B) ≤ rectHSNorm r (B-1) :=
    (rectHSNorm_mul_positive_contraction_right r hB hB1 ((B-1)*A)).trans
      (rectHSNorm_mul_positive_contraction_right r hA hA1 (B-1))
  have hsecond := rectHSNorm_mul_positive_contraction_left r hA hA1 (B-1)
  have h := rectHSNorm_add_le r ((B-1)*A*B) (A*(B-1))
  linarith

end SynchronousBinary.MatrixAnalysis
