import SynchronousBinary.Shared.Correlations.FiniteDimensionalGNS
import SynchronousBinary.Shared.Traces.VonNeumannPositiveNormality

/-! The concrete GNS trace extension is normal on directed positive operator suprema.
All trace values are preserved, and finite-dimensional inputs stay finite-dimensional. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))

theorem vonNeumannTrace_normal_positive :
    VonNeumannProjection.NormalOnPositive (vonNeumannAlgebra τ htr) (vonNeumannTrace τ htr) :=
  VonNeumannProjection.vectorTrace_normal_positive _ _

include htr in
theorem exists_normal_finite_vonNeumann_extension :
    ∃ (M : VonNeumannAlgebra τ.GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (π : A →⋆ₐ[ℂ] M.toStarSubalgebra),
      ν 1=τ 1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnPositive M ν ∧
      VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ V : M.toStarSubalgebra, star V*V=1 → V*star V=1) ∧
      (∀ a, ν (π a)=τ a) ∧ ((∀ a, τ (star a*a)=0 → a=0) → Function.Injective π) ∧
      (FiniteDimensional ℂ A → FiniteDimensional ℂ τ.GNS ∧ FiniteDimensional ℂ M.toStarSubalgebra) := by
  refine ⟨vonNeumannAlgebra τ htr,vonNeumannTrace τ htr,intoVonNeumann τ htr,
    vonNeumannTrace_one τ htr,vonNeumannTrace_cyclic τ htr,vonNeumannTrace_faithful τ htr,
    vonNeumannTrace_normal_positive τ htr,vonNeumannTrace_normal τ htr,
    vonNeumann_isometry_unitary τ htr,vonNeumannTrace_into τ htr,intoVonNeumann_injective τ htr,?_⟩
  intro hA
  letI := hA
  exact ⟨inferInstance,inferInstance⟩

end SynchronousBinary.TracialGNS
