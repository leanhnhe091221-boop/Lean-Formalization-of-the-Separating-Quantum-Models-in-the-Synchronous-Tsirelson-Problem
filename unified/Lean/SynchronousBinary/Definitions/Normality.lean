import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-! Order-theoretic normality: preservation of existing directed suprema of
nonempty sets of positive operators. The supremum hypothesis supplies boundedness;
no strong-limit or trace-limit conclusion is assumed. -/
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def NormalOnPositive (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) : Prop :=
  ∀ (s : Set M.toStarSubalgebra), s.Nonempty → DirectedOn (· ≤ ·) s →
    (∀ a∈s, 0≤a) → ∀ S : M.toStarSubalgebra, IsLUB s S →
      IsLUB ((fun a => (τ a).re) '' s) (τ S).re

end SynchronousBinary.VonNeumannProjection
