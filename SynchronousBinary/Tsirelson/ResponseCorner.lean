import SynchronousBinary.MatrixProjectionRankTrace
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-! The corner estimate in §12.2. The error bound for a diagonal block is
uniform in the matrix size and does not require a bound on the largest velocity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Periodic Bernoulli polynomial B₂({u}). -/
def bern (u : ℝ) : ℝ := Int.fract u ^ 2 - Int.fract u + 1/6

theorem bern_even (u : ℝ) : bern (-u) = bern u := by
  unfold bern
  by_cases h : Int.fract u = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]
    ring

theorem bern_period (u : ℝ) (k : ℤ) : bern (u + k) = bern u := by
  rw [bern, bern, Int.fract_add_intCast]

/-- The quadratic bound holds globally, also across other periods. -/
theorem bern_remainder (u : ℝ) :
    0 ≤ bern u - 1/6 + |u| ∧ bern u - 1/6 + |u| ≤ u ^ 2 := by
  have hb : bern |u| = bern u := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, bern_even]
  rw [← hb, ← sq_abs u]
  unfold bern
  by_cases h : |u| < 1
  · rw [Int.fract_eq_self.mpr ⟨abs_nonneg _, h⟩]
    constructor <;> nlinarith [sq_nonneg |u|]
  · have h₀ := Int.fract_nonneg |u|
    have h₁ := Int.fract_lt_one |u|
    have h₂ := not_lt.mp h
    constructor <;> nlinarith [sq_nonneg (Int.fract |u|),
      mul_nonneg h₀ (sub_nonneg.mpr h₁.le),
      mul_nonneg (abs_nonneg u) (sub_nonneg.mpr h₂)]

theorem bern_phase_bound (a u x : ℝ) (ha : 0 < a) :
    |bern u - 1/6 + a * (|x|)| ≤ u ^ 2 + |u - a*x| := by
  obtain ⟨h₁, h₂⟩ := bern_remainder u
  have h₃ := abs_abs_sub_abs_le_abs_sub u (a*x)
  rw [abs_mul, abs_of_pos ha] at h₃
  rw [abs_le] at h₃ ⊢
  constructor <;> linarith [sq_nonneg u]

variable {d : ℕ} {X : CMatrix d}

/-- The identity θ(|X|)/2 = max_Q θ(X(Q−I/2)) with an attaining spectral projection. -/
theorem absolute_variational (hX : Matrix.IsHermitian X) :
    IsGreatest ((fun Q => (normalizedTrace (X * Q)).re - (normalizedTrace X).re / 2) ''
        {Q : CMatrix d | IsStarProjection Q}) ((normalizedTrace (cfc (fun x : ℝ => |x|) X)).re / 2) := by
  have hval : (normalizedTrace (cfc (fun x : ℝ => |x|) X)).re / 2 =
      (normalizedTrace X⁺).re - (normalizedTrace X).re / 2 := by
    rw [matrix_posPart_eq_cfc, matrix_cfc_trace hX, matrix_cfc_trace hX,
      normalizedTrace_eq_eigenvalue_sum hX]
    have hsum : (∑ i, |hX.eigenvalues i|) =
        2 * (∑ i, max (hX.eigenvalues i) 0) - ∑ i, hX.eigenvalues i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases le_total 0 (hX.eigenvalues i) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]
        ring
      · rw [abs_of_nonpos h, max_eq_right h]
        ring
    rw [hsum]
    ring
  rw [hval]
  obtain ⟨Q, hQ, he, hmax⟩ := normalizedTrace_posPart_variational hX
  refine ⟨⟨Q, hQ, by dsimp only; rw [he]⟩, ?_⟩
  rintro z ⟨P, hP, rfl⟩
  have hp : IsStarProjection P := hP
  exact sub_le_sub (by rw [← he]; exact hmax P hp.nonneg hp.le_one) (le_refl _)

/-- Normalized trace bound for u(X), with the linearized phase a X.
Both error terms are measured against the empirical eigenvalue distribution. -/
theorem diagonal_corner_error (hX : Matrix.IsHermitian X)
    (u : ℝ → ℝ) (a : ℝ) (ha : 0 < a) :
    |(normalizedTrace (cfc (fun x => bern (u x) - 1/6) X)).re +
      a * (normalizedTrace (cfc (fun x : ℝ => |x|) X)).re| ≤
      (normalizedTrace (cfc (fun x => (u x)^2) X)).re +
      (normalizedTrace (cfc (fun x => |u x - a*x|) X)).re := by
  simp only [matrix_cfc_trace hX, ← mul_div_assoc, ← add_div, abs_div,
    Nat.abs_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => bern_phase_bound _ _ _ ha)

/-- Explicit normalized error in the regime a=κ/r. -/
theorem scaled_corner_error (hX : Matrix.IsHermitian X)
    (u : ℝ → ℝ) (κ r C δ : ℝ) (hk : 0 < κ) (hr : 0 < r)
    (h₂ : (normalizedTrace (cfc (fun x => (u x)^2) X)).re ≤ C * κ^2)
    (h₁ : (normalizedTrace (cfc (fun x => |u x - κ/r*x|) X)).re ≤ δ * κ) :
    |r/(2*κ) * (normalizedTrace (cfc (fun x => bern (u x) - 1/6) X)).re +
      (normalizedTrace (cfc (fun x : ℝ => |x|) X)).re / 2| ≤ r/2 * (C*κ + δ) := by
  have h := (diagonal_corner_error hX u (κ/r) (div_pos hk hr)).trans (add_le_add h₂ h₁)
  have h' := mul_le_mul_of_nonneg_left h (div_pos hr (mul_pos (by norm_num : (0:ℝ)<2) hk)).le
  rw [← abs_of_pos (div_pos hr (mul_pos (by norm_num : (0:ℝ)<2) hk)), ← abs_mul] at h'
  refine le_trans (le_of_eq ?_) (le_trans h' (le_of_eq ?_))
  · apply congrArg abs
    field_simp; ring
  · rw [abs_of_pos (div_pos hr (mul_pos (by norm_num : (0:ℝ)<2) hk))]
    field_simp

end SynchronousBinary.Tsirelson.Response
