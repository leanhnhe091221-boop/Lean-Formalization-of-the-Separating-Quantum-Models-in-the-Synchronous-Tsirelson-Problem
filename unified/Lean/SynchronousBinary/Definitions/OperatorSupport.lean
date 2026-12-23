import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! The actual left support projection onto the norm closure of the operator range. -/
noncomputable section
namespace SynchronousBinary.OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def leftSupport (T : H →L[ℂ] H) : H →L[ℂ] H := T.range.topologicalClosure.starProjection

end SynchronousBinary.OperatorSupport
