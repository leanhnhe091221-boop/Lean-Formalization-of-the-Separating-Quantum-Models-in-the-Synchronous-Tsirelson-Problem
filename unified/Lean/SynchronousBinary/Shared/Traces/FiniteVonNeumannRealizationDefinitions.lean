import SynchronousBinary.Shared.Traces.TracialWordDefinitions
import SynchronousBinary.Shared.Traces.DiffuseTraceDefinitions

/-! A concrete finite von Neumann realization of prescribed word moments.
Normality is expressed on projection joins, as in the existing trace-range development. -/
noncomputable section
namespace SynchronousBinary.TracialWords
open scoped ComplexOrder
universe u

structure FiniteVonNeumannRealization {ι : Type u} (f : List ι → ℂ) where
  Hilbert : Type u
  [normed : NormedAddCommGroup Hilbert]
  [inner : InnerProductSpace ℂ Hilbert]
  [complete : CompleteSpace Hilbert]
  algebra : VonNeumannAlgebra Hilbert
  trace : algebra.toStarSubalgebra →ₚ[ℂ] ℂ
  normalized : trace 1=1
  cyclic : ∀ a b, trace (a*b)=trace (b*a)
  faithful : ∀ a, trace (star a*a)=0 → a=0
  normal : VonNeumannProjection.NormalOnProjections algebra trace
  finite : ∀ V : algebra.toStarSubalgebra, star V*V=1 → V*star V=1
  projections : ι → algebra.toStarSubalgebra
  isProjection : ∀ i, IsStarProjection (projections i)
  moments : ∀ w : List ι, trace (w.map projections).prod=f w

attribute [instance] FiniteVonNeumannRealization.normed FiniteVonNeumannRealization.inner
  FiniteVonNeumannRealization.complete

end SynchronousBinary.TracialWords
