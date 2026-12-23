import SynchronousBinary.Matrix.Projections.MatrixProjectionSubrank

/-! Halving matrix projection ranks loses at most one normalized matrix unit
of trace. This dimension-dependent error vanishes in growing matrix models. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem matrixProjection_trace_rank {d : ℕ} {P : CMatrix d} (hP : IsStarProjection P) :
    (normalizedTrace P).re=(P.rank : ℝ)/d := by
  classical
  rw [normalizedTrace,Complex.div_natCast_re,hP.isSelfAdjoint.isHermitian.trace_eq_sum_eigenvalues,
    hP.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs]
  simp only [Complex.re_sum,Fintype.card_subtype,Finset.card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases matrixProjection_eigenvalues_mem hP i with hi | hi <;> simp [hi]

lemma half_rank_trace_error (r d : ℕ) (hd : 0 < d) :
    |((r/2 : ℕ) : ℝ)/d-(r : ℝ)/d/2|≤1/(d : ℝ) := by
  have hd' : (0 : ℝ)<d := by exact_mod_cast hd
  have hlo : 2*((r/2 : ℕ) : ℝ)≤r := by exact_mod_cast (show 2*(r/2)≤r by omega)
  have hhi : (r : ℝ)≤2*((r/2 : ℕ) : ℝ)+1 := by
    exact_mod_cast (show r≤2*(r/2)+1 by omega)
  have he : ((r/2 : ℕ) : ℝ)/d-(r : ℝ)/d/2=
      (2*((r/2 : ℕ) : ℝ)-r)/(2*d) := by field_simp
  rw [he,abs_div,abs_of_pos (show (0 : ℝ)<2*d by positivity)]
  have hb : |2*((r/2 : ℕ) : ℝ)-(r : ℝ)|≤2 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ 2/(2*(d : ℝ)) := div_le_div_of_nonneg_right hb (by positivity)
    _ = 1/(d : ℝ) := by ring

theorem exists_matrixHalfRankProjection {d : ℕ} (hd : 0 < d) {P : CMatrix d}
    (hP : IsStarProjection P) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ Q≤P ∧
      |(normalizedTrace Q).re-(normalizedTrace P).re/2|≤1/(d : ℝ) := by
  obtain ⟨Q,hQ,hle,hr⟩ := exists_matrixSubprojection_rank hP (P.rank/2) (Nat.div_le_self _ _)
  refine ⟨Q,hQ,hle,?_⟩
  rw [matrixProjection_trace_rank hQ,matrixProjection_trace_rank hP,hr]
  exact half_rank_trace_error P.rank d hd

end SynchronousBinary.MatrixAnalysis
