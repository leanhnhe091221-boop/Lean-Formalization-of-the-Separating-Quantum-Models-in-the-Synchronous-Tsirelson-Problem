import SynchronousBinary.Shared.Analysis.ScalarMatrixEmbedding
import SynchronousBinary.Shared.Projections.SpectralExpansionDefinitions

/-! Diagonal scalar operators and their coordinate quadratic coefficient. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped ComplexOrder BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def scalarDiagonal (ν : I → ℝ) : Matrix I I ℂ := Matrix.diagonal (fun i => (ν i:ℂ))

def positiveDiagonal (ν : I → ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if 0<ν i then 1 else 0)

def diagonalQuadratic {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ρ : A →ₚ[ℂ] ℂ) (ν : I → ℝ) (X : Matrix I I A) : ℝ :=
  ∑ i with 0<ν i, ∑ j with ν j<0, (ρ (star (X i j)*X i j)).re/(ν i-ν j)

end SynchronousBinary.MatrixSpectral
