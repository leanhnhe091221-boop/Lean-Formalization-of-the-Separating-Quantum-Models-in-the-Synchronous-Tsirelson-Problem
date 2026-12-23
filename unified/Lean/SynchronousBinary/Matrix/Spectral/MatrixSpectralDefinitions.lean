import Mathlib.Analysis.Matrix.Spectrum
import SynchronousBinary.Shared.Projections.SpectralExpansionDefinitions

/-! Distinct scalar matrix eigenvalues and their full eigenspace projections.
Repeated eigenvalues are grouped before constructing the finite resolution. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Matrix I I ℂ}

def values (hH : H.IsHermitian) : Finset ℝ := Finset.univ.image hH.eigenvalues

abbrev Level (hH : H.IsHermitian) := ↥(values hH)

def diagonalProjection (hH : H.IsHermitian) (r : ℝ) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if hH.eigenvalues i=r then 1 else 0)

def projection (hH : H.IsHermitian) (r : ℝ) : Matrix I I ℂ :=
  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary (diagonalProjection hH r)

def positiveProjection (hH : H.IsHermitian) : Matrix I I ℂ :=
  ∑ r : Level hH with 0<r.val, projection hH r.val

end SynchronousBinary.MatrixSpectral
