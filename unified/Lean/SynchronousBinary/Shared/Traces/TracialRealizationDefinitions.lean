import SynchronousBinary.Shared.Traces.TracialWordDefinitions
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Algebra.Star.StarProjection

/-! A realization records actual operators and a faithful positive trace.
No compactness, growth, or finite-dimensional approximation is assumed. -/
noncomputable section
namespace SynchronousBinary.TracialWords
open scoped ComplexOrder
universe u

structure FaithfulTracialRealization {ι : Type u} (f : List ι → ℂ) where
  Algebra : Type u
  [cstar : CStarAlgebra Algebra]
  [order : PartialOrder Algebra]
  [starOrdered : StarOrderedRing Algebra]
  trace : Algebra →ₚ[ℂ] ℂ
  normalized : trace 1 = 1
  cyclic : ∀ a b, trace (a*b) = trace (b*a)
  faithful : ∀ a, trace (star a*a) = 0 → a = 0
  projections : ι → Algebra
  isProjection : ∀ i, IsStarProjection (projections i)
  moments : ∀ w : List ι, trace (w.map projections).prod = f w

attribute [instance] FaithfulTracialRealization.cstar FaithfulTracialRealization.order
  FaithfulTracialRealization.starOrdered

end SynchronousBinary.TracialWords
