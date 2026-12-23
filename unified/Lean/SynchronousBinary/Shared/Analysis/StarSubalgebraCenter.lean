/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/StarSubalgebraCenter.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Complex.Basic

/-!
# The center of a star subalgebra, kept inside its original ambient algebra
-/

namespace SynchronousBinary.MatrixAnalysis

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

def starSubalgebraCenter (A : StarSubalgebra ℂ R) : StarSubalgebra ℂ R :=
  A ⊓ StarSubalgebra.centralizer ℂ (A : Set R)

theorem mem_starSubalgebraCenter_iff (A : StarSubalgebra ℂ R) (x : R) :
    x ∈ starSubalgebraCenter A ↔ x ∈ A ∧ ∀ y ∈ A, y * x = x * y := by
  change (x ∈ A ∧ x ∈ StarSubalgebra.centralizer ℂ (A : Set R)) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  exact ⟨fun h => ⟨h.1, fun y hy => (h.2 y hy).1⟩,
    fun h => ⟨h.1, fun y hy => ⟨h.2 y hy, h.2 (star y) (A.star_mem' hy)⟩⟩⟩

theorem starSubalgebraCenter_le (A : StarSubalgebra ℂ R) : starSubalgebraCenter A ≤ A := inf_le_left

end SynchronousBinary.MatrixAnalysis
