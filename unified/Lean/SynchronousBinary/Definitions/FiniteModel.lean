import SynchronousBinary.Definitions.Normality

noncomputable section
namespace SynchronousBinary.Six
open scoped ComplexOrder

/-- One underlying model for all three directions of a pencil. -/
structure FiniteModel where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  algebra : VonNeumannAlgebra H
  trace : algebra.toStarSubalgebra →ₚ[ℂ] ℂ
  normalized : trace 1 = 1
  cyclic : ∀ x y, trace (x*y) = trace (y*x)
  faithful : ∀ x, trace (star x*x) = 0 → x = 0
  normal : VonNeumannProjection.NormalOnPositive algebra trace
  finite : ∀ v : algebra.toStarSubalgebra, star v*v = 1 → v*star v = 1

attribute [instance] FiniteModel.normed FiniteModel.inner FiniteModel.complete

end SynchronousBinary.Six
