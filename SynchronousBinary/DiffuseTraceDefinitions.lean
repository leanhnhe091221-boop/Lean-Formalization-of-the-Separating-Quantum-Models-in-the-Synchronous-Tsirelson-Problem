import SynchronousBinary.VonNeumannProjectionLattice
import Mathlib.Algebra.Order.Module.PositiveLinearMap

/-! Diffuseness means absence of nonzero minimal projections. Normality here is the usual
preservation of directed suprema of projections by the real trace. Neither condition assumes
that a projection of a prescribed trace exists. -/
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Diffuse (M : VonNeumannAlgebra H) : Prop :=
  ∀ P : M.toStarSubalgebra, IsStarProjection P → P≠0 →
    ∃ Q : M.toStarSubalgebra, IsStarProjection Q ∧ Q≤P ∧ Q≠0 ∧ Q≠P

def NormalOnProjections (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) : Prop :=
  ∀ s : Set (Projection M), s.Nonempty → DirectedOn (· ≤ ·) s →
    IsLUB ((fun P : Projection M => (τ P.val).re) '' s) (τ (join M s).val).re

end SynchronousBinary.VonNeumannProjection
