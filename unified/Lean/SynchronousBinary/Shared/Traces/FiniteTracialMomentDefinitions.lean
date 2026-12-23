import SynchronousBinary.Definitions.Tables
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Star.StarProjection

/-! Actual finite-dimensional tracial C-star projection moments. Faithfulness is
not built into this definition; the finite GNS construction supplies it. -/
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder

def FiniteTracialRealizable {ι : Type*} (m : Moments ι) : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
    (_ : FiniteDimensional ℂ A) (τ : A →ₚ[ℂ] ℂ) (P : ι → A),
    τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ i, IsStarProjection (P i)) ∧
    ∀ i j, m i j=(τ (P i*P j)).re

end SynchronousBinary
