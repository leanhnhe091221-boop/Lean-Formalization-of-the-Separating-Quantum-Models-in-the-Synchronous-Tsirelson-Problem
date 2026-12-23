import Mathlib.Tactic

/-! A separated encoded quadratic value forces a gap between actual
coefficients, after accounting for the two uniform encoding errors. -/
namespace SynchronousBinary

theorem encoded_quadratic_gap (q₀ q₁ w₀ w₁ c₀ α β Δ η E : ℝ)
    (hα : 0≤α) (hw₀ : β+Δ≤w₀) (hw₁ : w₁≤β)
    (h₀ : |q₀-(c₀+α*w₀)|≤η) (h₁ : |q₁-(c₀+α*w₁)|≤η)
    (hcompare : q₀-q₁≤E) : α*Δ≤2*η+E := by
  have hlow := mul_le_mul_of_nonneg_left hw₀ hα
  have hhigh := mul_le_mul_of_nonneg_left hw₁ hα
  have he₀ := (abs_le.mp h₀).1
  have he₁ := (abs_le.mp h₁).2
  nlinarith

end SynchronousBinary
