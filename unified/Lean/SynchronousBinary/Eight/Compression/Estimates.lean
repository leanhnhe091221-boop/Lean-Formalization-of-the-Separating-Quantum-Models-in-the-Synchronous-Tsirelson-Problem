import SynchronousBinary.Definitions.Tables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SynchronousBinary

/-- Scalar spectral-rounding estimate used in Sections 4 and 4.5. -/
theorem scalar_rounding (s : ℝ) (hs : 0 ≤ s) :
    |s - (if s < 1/2 then 0 else 1)| ≤ 2 * |s*s-s| := by
  split_ifs with h
  · rw [sub_zero, abs_of_nonneg hs, abs_of_nonpos (by nlinarith : s*s-s ≤ 0)]
    nlinarith
  · by_cases h₁ : s ≤ 1
    · rw [abs_of_nonpos (by linarith : s-1 ≤ 0),
        abs_of_nonpos (by nlinarith : s*s-s ≤ 0)]
      nlinarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ s-1),
        abs_of_nonneg (by nlinarith : 0 ≤ s*s-s)]
      nlinarith [sq_nonneg (s-1)]

/-- Weighted coefficient errors in Lemma `eight-weights`. -/
theorem weighted_error {ι : Type*} [Fintype ι]
    (w v mass : ι → ℝ) (η : ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hs : ∑ i, mass i = 1)
    (he : ∀ i, |w i - v i| ≤ η) :
    |(∑ i, w i * mass i) - ∑ i, v i * mass i| ≤ η := by
  calc
    |(∑ i, w i * mass i) - ∑ i, v i * mass i| =
        |∑ i, (w i-v i)*mass i| := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, |(w i-v i)*mass i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |w i-v i| * mass i := by
      simp only [abs_mul, abs_of_nonneg (hm _)]
    _ ≤ ∑ i, η * mass i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (he i) (hm i)
    _ = η := by rw [← Finset.mul_sum, hs, mul_one]

theorem small_positive_parameter (gap bound radius : ℝ)
    (hg : 0 < gap) (hb : 0 ≤ bound) (hr : 0 < radius) :
    ∃ t : ℝ, 0 < t ∧ t < radius ∧ bound*t < gap := by
  refine ⟨min (radius/2) (gap/(2*(bound+1))), ?_, ?_, ?_⟩
  · exact lt_min (by positivity) (by positivity)
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have h := min_le_right (radius/2) (gap/(2*(bound+1)))
    have hd : 0 < 2*(bound+1) := by positivity
    have ht := (le_div_iff₀ hd).mp h
    have hp : 0 < min (radius/2) (gap/(2*(bound+1))) :=
      lt_min (by positivity) (by positivity)
    nlinarith

end SynchronousBinary
