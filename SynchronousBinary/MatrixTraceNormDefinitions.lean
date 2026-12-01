import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The unnormalized trace two-norm in matrix coordinates. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder BigOperators

def matrixTraceNorm {I A : Type*} [Fintype I] [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ρ : A →ₚ[ℂ] ℂ) (X : Matrix I I A) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (ρ (star (X i j)*X i j)).re)

end SynchronousBinary.MatrixSpectral
