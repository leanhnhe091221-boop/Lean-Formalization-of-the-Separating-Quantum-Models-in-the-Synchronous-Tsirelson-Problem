import Mathlib.Tactic

/-! Comparison of quadratic coefficients from one positive perturbation.
The constant and linear terms agree; the cubic errors are explicit. -/
namespace SynchronousBinary

theorem quadratic_expansion_comparison (f₁ f₂ a b q₁ q₂ C₁ C₂ t : ℝ)
    (ht : 0<t) (hf : f₁≤f₂)
    (h₁ : |f₁-(a+t*b+t^2*q₁)|≤C₁*t^3)
    (h₂ : |f₂-(a+t*b+t^2*q₂)|≤C₂*t^3) :
    q₁≤q₂+(C₁+C₂)*t := by
  have hsq : 0<t^2 := sq_pos_of_pos ht
  have h₁' := (abs_le.mp h₁).1
  have h₂' := (abs_le.mp h₂).2
  have hh : q₁*t^2≤(q₂+(C₁+C₂)*t)*t^2 := by nlinarith
  exact (mul_le_mul_iff_left₀ hsq).mp hh

end SynchronousBinary
