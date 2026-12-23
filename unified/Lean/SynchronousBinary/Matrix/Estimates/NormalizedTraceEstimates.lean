import SynchronousBinary.Shared.Analysis.PositiveMatrixRounding
import Mathlib.Tactic.Module

/-! Dimension-independent trace estimates and the pair-sum variance identity used for POVM recovery. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma rectHSNorm_normalize (r : ℕ) (A : CMatrix d) :
    rectHSNorm r A=rectHSNorm 1 A/Real.sqrt r := by
  simp only [rectHSNorm,Nat.cast_one,Real.sqrt_one,div_one]

lemma normalized_real_trace_star_mul_le (r : ℕ) (A B : CMatrix d) :
    |(star A*B).trace.re/(r:ℝ)| ≤ rectHSNorm r A*rectHSNorm r B := by
  have h := div_le_div_of_nonneg_right (real_trace_star_mul_le A B) (Nat.cast_nonneg r)
  rw [rectHSNorm_normalize r A,rectHSNorm_normalize r B,div_mul_div_comm,
    ← pow_two,Real.sq_sqrt (Nat.cast_nonneg r)]
  simpa only [abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)] using h

lemma normalized_real_trace_pair_error (r : ℕ) (A B F G : CMatrix d) :
    |(star A*B).trace.re/r-(star F*G).trace.re/r| ≤
      rectHSNorm r (A-F)*rectHSNorm r B+rectHSNorm r F*rectHSNorm r (B-G) := by
  have he : (star A*B).trace.re/r-(star F*G).trace.re/r =
      (star (A-F)*B).trace.re/r+(star F*(B-G)).trace.re/r := by
    simp only [star_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add
    (normalized_real_trace_star_mul_le r _ _) (normalized_real_trace_star_mul_le r _ _))

lemma positive_contraction_normalized_hs_le_one (hd : 0<d) {A : CMatrix d}
    (hA : 0 ≤ A) (hA1 : A ≤ 1) : rectHSNorm d A ≤ 1 := by
  letI : NeZero d := ⟨hd.ne'⟩
  have h := rectHSNorm_mul_positive_contraction_left d hA hA1 (1 : CMatrix d)
  simpa only [Matrix.mul_one,rectHSNorm_eq_hsNorm,hsNorm_one] using h

lemma normalized_pair_sum_variance (hd : 0<d) {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (c : ℝ) :
    rectHSNorm d (A+B-(c:ℂ) • (1 : CMatrix d))^2 =
      (A*A).trace.re/d+2*((A*B).trace.re/d)+(B*B).trace.re/d-
        2*c*(A.trace.re/d+B.trace.re/d)+c^2 := by
  let X := A+B-(c:ℂ) • (1 : CMatrix d)
  have hx : star X=X := by simp [X,star_sub,star_add,star_smul,hA.star_eq,hB.star_eq]
  have he : X*X=A*A+A*B+B*A+B*B-(2*(c:ℂ)) • A-(2*(c:ℂ)) • B+
      ((c:ℂ)^2) • (1 : CMatrix d) := by
    dsimp [X]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,smul_smul]
    module
  change rectHSNorm d X^2=_
  rw [rectHSNorm_sq_trace_div,hx,he]
  simp only [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,Complex.add_re,Complex.sub_re,smul_eq_mul,Matrix.trace_mul_comm B A,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im,
    mul_zero,zero_mul,add_zero,sub_zero,pow_two]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  norm_num
  field_simp
  ring

end SynchronousBinary.MatrixAnalysis
