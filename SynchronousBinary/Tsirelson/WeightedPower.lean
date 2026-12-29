import SynchronousBinary.Tsirelson.WeightedEliminate
import SynchronousBinary.MatrixNormControlledRepresentatives
import SynchronousBinary.MatrixTraceRightAction
import SynchronousBinary.MatrixTraceMetric

/-! A uniform operator norm bound from marginal moments alone.
This permits diagonal extraction from arbitrary matrix-limit optimizers,
including optimizers whose given representatives have no common bound. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open MatrixAnalysis Filter
open scoped Topology

theorem growth_bound (a : ℕ → ℝ) (h : ∀ n, 0 ≤ a n)
    (hc : ∀ n, a n ^ 2 ≤ a 0 * a (n+n))
    (B K : ℝ) (hK : 0 < K) (hb : ∀ n, a n ≤ B * K^n) :
    a 1 ≤ K * a 0 := by
  have h0 := h 0
  rcases h0.eq_or_lt with hzero|hpos
  · have hs := hc 1
    rw [← hzero, zero_mul] at hs
    rw [← hzero, mul_zero]
    nlinarith
  by_contra! ht
  let r := a 1 / (K * a 0)
  have hr : 1 < r := (one_lt_div (mul_pos hK hpos)).mpr ht
  have hl (m : ℕ) : (r*K)^(2^m) * a 0 ≤ a (2^m) := by
    induction m with
    | zero =>
      simp only [pow_zero, pow_one, r]
      field_simp
      exact le_rfl
    | succ m ih =>
      have hs := (pow_le_pow_left₀
        (mul_nonneg (pow_nonneg (mul_nonneg (by linarith : 0 ≤ r) hK.le) _) hpos.le) ih 2).trans
        (hc (2^m))
      rw [mul_pow, ← pow_mul, ← pow_succ, ← mul_two, ← pow_succ, pow_two (a 0)] at hs
      apply (mul_le_mul_iff_right₀ hpos).mp
      convert hs using 1
      ring
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (B / a 0) hr
  have hm' : B / a 0 < r^(2^m) := hm.trans_le
    (pow_le_pow_right₀ hr.le (Nat.lt_two_pow_self (n := m)).le)
  have hs := (hl m).trans (hb _)
  rw [mul_pow, mul_right_comm] at hs
  exact not_lt.mpr ((mul_le_mul_iff_left₀ (pow_pos hK _)).mp hs)
    ((div_lt_iff₀ hpos).mp hm')

variable (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)

theorem power_norm (X : MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ))
    (hX : IsSelfAdjoint X) (K : ℝ) (hK : 0 < K)
    (hm : ∀ r : ℕ, (matrixUltratrace d hd (hyperfilter ℕ) (X^(r+r))).re ≤ K^(r+r)) :
    ‖matrixLeftRepresentation d hd (hyperfilter ℕ) X‖ ≤ K := by
  let U := hyperfilter ℕ
  let E := matrixHilbertEmbedding d hd U
  apply ContinuousLinearMap.opNorm_le_bound _ hK.le
  intro v
  refine (matrixHilbertEmbedding_dense d hd U).induction_on v ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro y
  rw [matrixLeftRepresentation_apply]
  let a (r : ℕ) := ‖E (X^r*y)‖
  have hc (r : ℕ) : a r ^ 2 ≤ a 0 * a (r+r) := by
    have eq : inner ℂ (E (X^r*y)) (E (X^r*y)) =
        inner ℂ (E y) (E (X^(r+r)*y)) := by
      unfold E
      rw [matrixHilbertEmbedding_inner, matrixHilbertEmbedding_inner,
        star_mul, (hX.pow _).star_eq, pow_add]
      simp only [mul_assoc]
    have hs := norm_inner_le_norm (𝕜 := ℂ) (E y) (E (X^(r+r)*y))
    rw [← eq, ← inner_self_re_eq_norm, inner_self_eq_norm_sq] at hs
    simpa only [a, pow_zero, one_mul] using hs
  have hp (r : ℕ) : ‖E (X^r)‖ ≤ K^r := by
    unfold E
    rw [matrixHilbertEmbedding_norm, matrixTraceSpace_norm, (hX.pow _).star_eq, ← pow_add]
    apply Real.sqrt_le_iff.mpr
    exact ⟨(pow_pos hK _).le, by simpa only [pow_two, ← pow_add] using hm r⟩
  let T := matrixRightOperator d hd U y
  have hb (r : ℕ) : a r ≤ ‖T‖ * K^r := by
    have h := (T.le_opNorm (E (X^r))).trans (mul_le_mul_of_nonneg_left (hp r) (norm_nonneg T))
    simpa only [T, E, matrixRightOperator_apply] using h
  simpa only [a, E, pow_one, pow_zero, one_mul] using
    growth_bound a (fun _ => norm_nonneg _) hc ‖T‖ K hK hb

end SynchronousBinary.Tsirelson.Weighted
