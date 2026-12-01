import SynchronousBinary.Definitions
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.StarProjection

/-! The four-projection endpoint. This is an unproved Comparator challenge,
not a theorem exported by the library. It quantifies over actual C⋆-algebras,
normalized positive complex-linear traces and self-adjoint projections.
There is no growth, nuclearity, or approximability hypothesis. -/
open scoped ComplexOrder

namespace FourMain

theorem four_projection_approximation
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b : A, τ (a*b) = τ (b*a))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) :
    SynchronousBinary.MatrixApproximable (fun i j => (τ (P i*P j)).re) := by
  sorry

end FourMain
