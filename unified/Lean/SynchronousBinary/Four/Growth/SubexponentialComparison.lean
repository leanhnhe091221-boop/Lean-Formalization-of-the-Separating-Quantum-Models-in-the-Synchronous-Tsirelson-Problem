import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Removing a dimension factor from norm estimates for repeated squares. -/
noncomputable section
namespace SynchronousBinary.GrowthAnalysis
open Filter Topology

theorem subexponential_scaled_square_roots (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hg : Tendsto (fun n => d n ^ ((1 : ℝ)/n)) atTop (𝓝 1))
    (m : ℕ) (hm : 0 < m) :
    Tendsto (fun k : ℕ => d (m*2^k) ^ ((1 : ℝ)/(2^k : ℕ))) atTop (𝓝 1) := by
  have hpath : Tendsto (fun k : ℕ => m*2^k) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ)<2))
    intro k
    simpa using Nat.mul_le_mul_right (2^k) hm
  have h := (hg.comp hpath).pow m
  simp only [one_pow] at h
  convert h using 1
  funext k
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul_natCast (hd _)]
  congr 1
  push_cast
  field_simp

theorem le_of_subexponential_power_bounds (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hg : Tendsto (fun n => d n ^ ((1 : ℝ)/n)) atTop (𝓝 1))
    (m : ℕ) (hm : 0 < m) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbound : ∀ k : ℕ, x^(2^k) ≤ d (m*2^k) * y^(2^k)) : x ≤ y := by
  have hb (k : ℕ) : x ≤ d (m*2^k) ^ ((1 : ℝ)/(2^k : ℕ)) * y := by
    have h := Real.rpow_le_rpow (pow_nonneg hx _) (hbound k)
      (show 0 ≤ (1 : ℝ)/(2^k : ℕ) by positivity)
    simpa only [Real.mul_rpow (hd _) (pow_nonneg hy _), one_div,
      Real.pow_rpow_inv_natCast hx (by positivity : (2^k : ℕ) ≠ 0),
      Real.pow_rpow_inv_natCast hy (by positivity : (2^k : ℕ) ≠ 0)] using h
  have hlim := (subexponential_scaled_square_roots d hd hg m hm).mul_const y
  exact ge_of_tendsto' (by simpa only [one_mul] using hlim) hb

end SynchronousBinary.GrowthAnalysis
