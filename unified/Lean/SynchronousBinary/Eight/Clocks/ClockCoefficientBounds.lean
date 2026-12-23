import SynchronousBinary.Eight.Clocks.ClockCoordinateDefinitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The square-root coefficients and their exact kernel ratio. -/
namespace SynchronousBinary.ClockCoordinates

lemma s_sq {x : ℝ} (hx : x ≤ 1) : s x^2=(1-x)/2 :=
  Real.sq_sqrt (by linarith)
lemma c_sq {x : ℝ} (hx : 0 ≤ x) : c x^2=(1+x)/2 :=
  Real.sq_sqrt (by linarith)
lemma coefficients_unit {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : s x^2+c x^2=1 := by
  rw [s_sq hx1,c_sq hx]
  ring
lemma c_pos {x : ℝ} (hx : 0 ≤ x) : 0<c x := Real.sqrt_pos.mpr (by linarith)
lemma s_div_c {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : s x/c x=Real.sqrt (rho x) := by
  unfold s c rho
  rw [← Real.sqrt_div (by linarith : 0 ≤ (1-x)/2)]
  congr 1
  field_simp
lemma c_mul_sqrt_rho {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    c x*Real.sqrt (rho x)=s x := by
  rw [← s_div_c hx hx1]
  exact mul_div_cancel₀ _ (ne_of_gt (c_pos hx))

end SynchronousBinary.ClockCoordinates
