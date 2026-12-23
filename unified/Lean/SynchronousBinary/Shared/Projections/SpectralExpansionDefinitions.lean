import SynchronousBinary.Shared.Projections.SpectralSylvesterDefinitions
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! Explicit gap, perturbation radius and spectral quadratic coefficient. -/
noncomputable section
namespace SynchronousBinary.FiniteSpectral
open scoped BigOperators ComplexOrder
variable {I : Type*} [Fintype I]

def spectralGap (ν : I → ℝ) : ℝ := (1+∑ i, |ν i|⁻¹)⁻¹

def expansionRadius (ν : I → ℝ) : ℝ :=
  min 1 (spectralGap ν/(2*(3+3*sylvesterBound ν)))

def spectralQuadratic {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (e : I → A) (ν : I → ℝ) (U : A) : ℝ :=
  ∑ i with 0<ν i, ∑ j with ν j<0,
    (τ (star (e i*U*e j)*(e i*U*e j))).re/(ν i-ν j)

end SynchronousBinary.FiniteSpectral
