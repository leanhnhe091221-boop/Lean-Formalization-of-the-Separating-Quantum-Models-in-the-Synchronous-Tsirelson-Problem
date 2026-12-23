import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Compression to a closed Hilbert subspace and extension by zero. -/
noncomputable section
namespace SynchronousBinary.OperatorCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def extend (K : Submodule ℂ H) [CompleteSpace K] (T : K →L[ℂ] K) : H →L[ℂ] H :=
  K.subtypeL.comp (T.comp K.orthogonalProjectionOnto)

def compress (K : Submodule ℂ H) [CompleteSpace K] (a : H →L[ℂ] H) : K →L[ℂ] K :=
  K.orthogonalProjectionOnto.comp (a.comp K.subtypeL)

end SynchronousBinary.OperatorCorner
