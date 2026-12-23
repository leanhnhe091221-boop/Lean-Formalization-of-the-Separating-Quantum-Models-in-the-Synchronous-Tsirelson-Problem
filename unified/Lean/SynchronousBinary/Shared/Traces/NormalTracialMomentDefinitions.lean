import SynchronousBinary.Definitions.Tables
import SynchronousBinary.Shared.Traces.VectorTraceDefinitions
import SynchronousBinary.Definitions.Normality
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The paper's moment sets, defined by actual finite von Neumann algebras and
faithful normal tracial states. Finite means every isometry is unitary;
the finite-dimensional subset restricts the algebra, not its chosen Hilbert representation. -/
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder

structure NormalTracialRealization {ι : Type} (m : Moments ι) where
  Hilbert : Type
  [normed : NormedAddCommGroup Hilbert]
  [inner : InnerProductSpace ℂ Hilbert]
  [complete : CompleteSpace Hilbert]
  algebra : VonNeumannAlgebra Hilbert
  trace : algebra.toStarSubalgebra →ₚ[ℂ] ℂ
  normalized : trace 1=1
  cyclic : ∀ a b, trace (a*b)=trace (b*a)
  faithful : ∀ a, trace (star a*a)=0 → a=0
  normal : VonNeumannProjection.NormalOnPositive algebra trace
  finite : ∀ V : algebra.toStarSubalgebra, star V*V=1 → V*star V=1
  projections : ι → algebra.toStarSubalgebra
  isProjection : ∀ i, IsStarProjection (projections i)
  moments : ∀ i j, m i j=(trace (projections i*projections j)).re

attribute [instance] NormalTracialRealization.normed NormalTracialRealization.inner
  NormalTracialRealization.complete

def normalTracialMomentSet (ι : Type) : Set (Moments ι) :=
  {m | Nonempty (NormalTracialRealization m)}

def finiteNormalTracialMomentSet (ι : Type) : Set (Moments ι) :=
  {m | ∃ r : NormalTracialRealization m, FiniteDimensional ℂ r.algebra.toStarSubalgebra}

end SynchronousBinary
