import SynchronousBinary.Definitions.Tables
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace SynchronousBinary

def anticommutator {A : Type*} [Ring A] (x y : A) : A := x*y+y*x

section Ring
variable {A : Type*} [Ring A]

theorem anticommutator_commutes_left (x y : A) (hx : x*x=0) :
    x * anticommutator x y = anticommutator x y * x := by
  dsimp [anticommutator]
  noncomm_ring [hx]
  simp only [← mul_assoc, hx, zero_mul, zero_add]

theorem anticommutator_commutes_right (x y : A) (hy : y*y=0) :
    y * anticommutator x y = anticommutator x y * y := by
  dsimp [anticommutator]
  noncomm_ring [hy]
  simp only [← mul_assoc, hy, zero_mul, add_zero]

/-- The three-letter relation after quotienting by the central sum. -/
theorem three_anticommutators (x y z : A)
    (hx : x*x=0) (hy : y*y=0) (hz : z*z=0)
    (hs : (x+y+z)*(x+y+z)=0) :
    anticommutator x y + anticommutator x z + anticommutator y z = 0 := by
  dsimp [anticommutator]
  linear_combination (norm := noncomm_ring) hs - hx - hy - hz

/-- The nontrivial centrality step in the equal-weight word-count lemma. -/
theorem anticommutator_commutes_third (x y z : A) (hz : z*z=0)
    (hs : anticommutator x y + anticommutator x z + anticommutator y z = 0) :
    z * anticommutator x y = anticommutator x y * z := by
  have h₁ := anticommutator_commutes_right x z hz
  have h₂ := anticommutator_commutes_right y z hz
  have h₃ : anticommutator x y = -(anticommutator x z + anticommutator y z) := by
    linear_combination (norm := noncomm_ring) hs
  rw [h₃, mul_neg, neg_mul, mul_add, add_mul, h₁, h₂]

theorem reverse_three_letters (x y z : A) :
    z*y*x = -x*y*z + anticommutator x y*z -
      y*anticommutator x z + anticommutator y z*x := by
  dsimp [anticommutator]
  noncomm_ring

theorem ordered_three_letters (x y z : A)
    (h : y * anticommutator x z = anticommutator x z * y) :
    z*y*x = -x*y*z + anticommutator x y*z -
      anticommutator x z*y + anticommutator y z*x := by
  rw [reverse_three_letters, h]

end Ring

/-- The polynomial upper bound summed at the end of Section 3.
The dimension/spanning argument needed to apply it is not assumed here. -/
theorem sum_square_bound (k : ℕ) :
    6 * (∑ j ∈ Finset.range (k+1), (j+1)^2) = (k+1)*(k+2)*(2*k+3) := by
  induction k with
  | zero => norm_num
  | succ k hk =>
    rw [Finset.sum_range_succ]
    nlinarith

end SynchronousBinary
