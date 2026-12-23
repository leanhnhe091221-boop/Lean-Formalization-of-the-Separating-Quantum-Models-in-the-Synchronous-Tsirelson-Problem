import SynchronousBinary.Matrix.Spectral.MatrixSpectralDefinitions
import SynchronousBinary.Shared.Analysis.ScalarMatrixEmbedding
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! The paper's quadratic coefficient on matrices over a tracial algebra,
summed over distinct positive and negative scalar eigenvalues. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder BigOperators
variable {I A : Type*} [Fintype I] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def amplifiedQuadratic (ρ : A →ₚ[ℂ] ℂ) {H : Matrix I I ℂ} (hH : H.IsHermitian)
    (X : Matrix I I A) : ℝ :=
  ∑ r : Level hH with 0<r.val, ∑ s : Level hH with s.val<0,
    let block := scalarEmbedding (projection hH r.val)*X*scalarEmbedding (projection hH s.val)
    (∑ i, ρ ((star block*block) i i)).re/(r.val-s.val)

end SynchronousBinary.MatrixSpectral
