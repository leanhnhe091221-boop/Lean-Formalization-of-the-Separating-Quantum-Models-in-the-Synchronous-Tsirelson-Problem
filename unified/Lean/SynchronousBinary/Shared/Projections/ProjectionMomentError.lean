import SynchronousBinary.Shared.Rigidity.HilbertSchmidtTrace

/-! Second-moment error of rounded compressions, with a quadratic bound for integration. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ}

lemma projection_hs_norm_sq {P : CMatrix d} (hP : IsStarProjection P) :
    rectHSNorm 1 P^2=P.trace.re := by
  rw [rectHSNorm_sq_trace,hP.isSelfAdjoint.star_eq,hP.isIdempotentElem.eq]

lemma projection_mul_hs_le {P : CMatrix d} (hP : IsStarProjection P) (X : CMatrix d) :
    rectHSNorm 1 (P*X) ≤ rectHSNorm 1 X := by
  have h := real_trace_mono (star_left_conjugate_le_conjugate hP.le_one X)
  simp only [Matrix.mul_one] at h
  have he : star (P*X)*(P*X)=star X*P*X := by
    rw [star_mul,hP.isSelfAdjoint.star_eq,Matrix.mul_assoc (star X),
      ← Matrix.mul_assoc P,hP.isIdempotentElem.eq,← Matrix.mul_assoc]
  have hsq : rectHSNorm 1 (P*X)^2 ≤ rectHSNorm 1 X^2 := by
    simpa only [rectHSNorm_sq_trace,he] using h
  nlinarith [rectHSNorm_nonneg 1 (P*X),rectHSNorm_nonneg 1 X]

lemma projection_hs_mono {P E : CMatrix d} (hP : IsStarProjection P)
    (hE : IsStarProjection E) (hle : P ≤ E) : rectHSNorm 1 P ≤ rectHSNorm 1 E := by
  have h := real_trace_mono hle
  rw [← projection_hs_norm_sq hP,← projection_hs_norm_sq hE] at h
  nlinarith [rectHSNorm_nonneg 1 P,rectHSNorm_nonneg 1 E]

lemma trace_pair_density (P Q D : CMatrix d) (hP : IsSelfAdjoint P) (hD : IsSelfAdjoint D) :
    (star (P*D)*(Q*D)).trace=(P*Q*(D*D)).trace := by
  simp only [star_mul,hP.star_eq,hD.star_eq,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm D]
  simp only [Matrix.mul_assoc]

lemma real_trace_pair_error (A B F G : CMatrix d) :
    |(star A*B).trace.re-(star F*G).trace.re| ≤
      rectHSNorm 1 (A-F)*rectHSNorm 1 B+rectHSNorm 1 F*rectHSNorm 1 (B-G) := by
  have he : (star A*B).trace.re-(star F*G).trace.re =
      (star (A-F)*B).trace.re+(star F*(B-G)).trace.re := by
    simp only [star_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (real_trace_star_mul_le _ _) (real_trace_star_mul_le _ _))

theorem rounded_compression_pair_error {E P Q : CMatrix d}
    (hE : IsStarProjection E) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    |(P*Q*E).trace.re-(matrixHalfProjection (E*P*E)*matrixHalfProjection (E*Q*E)).trace.re| ≤
      rectHSNorm 1 E*(rectHSNorm 1 (E*P-P*E)+rectHSNorm 1 (E*Q-Q*E)) := by
  let F := matrixHalfProjection (E*P*E)
  let G := matrixHalfProjection (E*Q*E)
  have hF : IsStarProjection F := matrixHalfProjection_isStarProjection _
  have hFE : F ≤ E := (hF.le_iff_mul_eq_left hE).mpr (rounded_compression_supported hE hP)
  have hp := rounded_compression_commutator_error hE hP
  have hq := rounded_compression_commutator_error hE hQ
  have hp' : rectHSNorm 1 (P*E-F) ≤ rectHSNorm 1 (E*P-P*E) := by
    nlinarith [rectHSNorm_nonneg 1 (P*E-F),rectHSNorm_nonneg 1 (E*P-P*E)]
  have hq' : rectHSNorm 1 (Q*E-G) ≤ rectHSNorm 1 (E*Q-Q*E) := by
    nlinarith [rectHSNorm_nonneg 1 (Q*E-G),rectHSNorm_nonneg 1 (E*Q-Q*E)]
  have h := real_trace_pair_error (P*E) (Q*E) F G
  rw [trace_pair_density P Q E hP.isSelfAdjoint hE.isSelfAdjoint,hE.isIdempotentElem.eq,
    hF.isSelfAdjoint.star_eq] at h
  refine h.trans ?_
  calc
    _ ≤ rectHSNorm 1 (E*P-P*E)*rectHSNorm 1 E+
        rectHSNorm 1 E*rectHSNorm 1 (E*Q-Q*E) := add_le_add
      (mul_le_mul hp' (projection_mul_hs_le hQ E) (rectHSNorm_nonneg 1 _) (rectHSNorm_nonneg 1 _))
      (mul_le_mul (projection_hs_mono hF hE hFE) hq' (rectHSNorm_nonneg 1 _) (rectHSNorm_nonneg 1 _))
    _ = _ := by ring

lemma young_pair_bound (a b c t : ℝ) (ht : 0<t) :
    a*(b+c) ≤ t*a^2+(b^2+c^2)/(2*t) := by
  apply (mul_le_mul_iff_left₀ (show 0<2*t by positivity)).mp
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt (show 0<2*t by positivity))]
  have h := add_nonneg (sq_nonneg (t*a-b)) (sq_nonneg (t*a-c))
  nlinarith

theorem rounded_compression_pair_error_quadratic {E P Q : CMatrix d}
    (hE : IsStarProjection E) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (t : ℝ) (ht : 0<t) :
    |(P*Q*E).trace.re-(matrixHalfProjection (E*P*E)*matrixHalfProjection (E*Q*E)).trace.re| ≤
      t*rectHSNorm 1 E^2+(rectHSNorm 1 (E*P-P*E)^2+rectHSNorm 1 (E*Q-Q*E)^2)/(2*t) :=
  (rounded_compression_pair_error hE hP hQ).trans (young_pair_bound _ _ _ t ht)

end SynchronousBinary.MatrixAnalysis
