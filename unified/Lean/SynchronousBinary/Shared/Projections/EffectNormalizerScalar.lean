import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar bounds for correcting a sum of positive contractions. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis

def effectNormalizer (s : ℝ) : ℝ := (Real.sqrt (max 1 s))⁻¹

lemma effectNormalizer_bounds (s : ℝ) : 0 ≤ effectNormalizer s ∧ effectNormalizer s ≤ 1 := by
  have hm : 1 ≤ max (1:ℝ) s := le_max_left _ _
  have hs : 1 ≤ Real.sqrt (max (1:ℝ) s) := by
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hm)
  exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_le_one_of_one_le₀ hs⟩

lemma effectNormalizer_low {s : ℝ} (hs : s ≤ 1) : effectNormalizer s=1 := by
  simp [effectNormalizer,max_eq_left hs]

lemma effectNormalizer_sandwich {s : ℝ} (hs : 0 ≤ s) :
    effectNormalizer s*s*effectNormalizer s = min s 1 := by
  by_cases h : s ≤ 1
  · rw [effectNormalizer_low h,min_eq_left h,one_mul,mul_one]
  · have hpos : 0<s := by linarith
    have hsqrt : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [effectNormalizer,max_eq_right (by linarith),min_eq_right (by linarith)]
    field_simp
    nlinarith [Real.sq_sqrt hs]

lemma effectNormalizer_error {s : ℝ} (hs : 0 ≤ s) :
    2*|effectNormalizer s-1| ≤ |s-1| := by
  by_cases h : s ≤ 1
  · rw [effectNormalizer_low h,sub_self,abs_zero,mul_zero]
    exact abs_nonneg _
  · have hs1 : 1 ≤ s := by linarith
    have hr : 1 ≤ Real.sqrt s := (Real.le_sqrt (by norm_num) hs).mpr (by simpa using hs1)
    have hrpos : 0<Real.sqrt s := by linarith
    have hsq := Real.sq_sqrt hs
    have he := mul_nonneg (sq_nonneg (Real.sqrt s-1)) (show 0 ≤ Real.sqrt s+2 by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr (effectNormalizer_bounds s).2),neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hs1)]
    change 2*(1-(Real.sqrt (max 1 s))⁻¹) ≤ s-1
    rw [max_eq_right hs1]
    apply (mul_le_mul_iff_left₀ hrpos).mp
    simp only [sub_mul,one_mul,inv_mul_cancel₀ (ne_of_gt hrpos),mul_assoc]
    nlinarith

lemma effectNormalizer_residual {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ 1-min s 1 ∧ |1-min s 1| ≤ |s-1| := by
  refine ⟨sub_nonneg.mpr (min_le_right _ _),?_⟩
  by_cases h : s ≤ 1
  · rw [min_eq_left h,abs_sub_comm]
  · rw [min_eq_right (by linarith),sub_self,abs_zero]
    exact abs_nonneg _

end SynchronousBinary.MatrixAnalysis
