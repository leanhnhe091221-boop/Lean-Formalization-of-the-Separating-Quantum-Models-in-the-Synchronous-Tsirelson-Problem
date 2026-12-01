import SynchronousBinary.FourProjectionApproximation

/-! Proof of the unchanged independent four-projection matrix-approximation interface. -/
open scoped ComplexOrder
namespace FourMain

theorem four_projection_approximation
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b : A, τ (a*b) = τ (b*a))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) :
    SynchronousBinary.MatrixApproximable (fun i j => (τ (P i*P j)).re) := by
  exact SynchronousBinary.four_projection_matrixApproximable τ hτ htr P hP

end FourMain
