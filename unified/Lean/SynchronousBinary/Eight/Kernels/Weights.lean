import SynchronousBinary.Definitions.Tables
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace SynchronousBinary

def rho (x : ℝ) : ℝ := (1-x)/(1+x)

def weightKernel (γ x y : ℝ) : ℝ :=
  (rho y/(γ*x+y) + rho x/(γ*y+x))/2

theorem weightKernel_symmetric (γ x y : ℝ) :
    weightKernel γ x y = weightKernel γ y x := by
  unfold weightKernel
  ring

theorem rho_normalization (x : ℝ) (hx : 1+x ≠ 0) :
    1+rho x = 2/(1+x) := by
  unfold rho
  field_simp
  ring

/-- An exact rational certificate for the mixed-sign mechanism in Appendix B.
These are two atoms, not the periodic orbit measures of the subsequent lemma. -/
theorem kernel_positive_direction :
    0 < weightKernel 256 (1/65536) (1/65536) := by
  norm_num [weightKernel, rho]

theorem kernel_negative_direction :
    weightKernel 256 (1/65536) (1/65536) -
      (1/8)*weightKernel 256 (1/65536) (1/16777216) +
      (1/256)*weightKernel 256 (1/16777216) (1/16777216) < 0 := by
  norm_num [weightKernel, rho]

end SynchronousBinary
