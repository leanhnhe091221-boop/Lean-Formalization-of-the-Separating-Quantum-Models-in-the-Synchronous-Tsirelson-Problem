import SynchronousBinary.Shared.Traces.TracialGNSVonNeumannRealization
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! GNS completion and the faithful von Neumann realization stay finite-dimensional. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [FiniteDimensional ℂ A] (τ : A →ₚ[ℂ] ℂ)

instance preGNS_finiteDimensional : FiniteDimensional ℂ τ.PreGNS :=
  FiniteDimensional.of_injective τ.ofPreGNS.toLinearMap τ.ofPreGNS.injective

lemma toGNS_surjective : Function.Surjective (fun x : τ.PreGNS => (x : τ.GNS)) := by
  let f : τ.PreGNS →ₗ[ℂ] τ.GNS := UniformSpace.Completion.toComplL.toLinearMap
  have hc : IsClosed (LinearMap.range f : Set τ.GNS) :=
    (LinearMap.range f).closed_of_finiteDimensional
  intro x
  have hx : x ∈ closure (Set.range f) := UniformSpace.Completion.denseRange_coe x
  change x ∈ closure (LinearMap.range f : Set τ.GNS) at hx
  rw [hc.closure_eq] at hx
  exact hx

instance gns_finiteDimensional : FiniteDimensional ℂ τ.GNS :=
  FiniteDimensional.of_surjective UniformSpace.Completion.toComplL.toLinearMap (toGNS_surjective τ)

instance vonNeumann_finiteDimensional (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    FiniteDimensional ℂ (vonNeumannAlgebra τ htr).toStarSubalgebra :=
  FiniteDimensional.of_injective (vonNeumannAlgebra τ htr).toStarSubalgebra.subtype.toLinearMap
    (fun _ _ h => Subtype.ext h)

theorem exists_finiteDimensional_faithful_extension (htr : ∀ a b, τ (a*b)=τ (b*a)) :
    ∃ (M : VonNeumannAlgebra τ.GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (π : A →⋆ₐ[ℂ] M.toStarSubalgebra),
      FiniteDimensional ℂ τ.GNS ∧ FiniteDimensional ℂ M.toStarSubalgebra ∧
      ν 1=τ 1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ a, ν (π a)=τ a) :=
  ⟨vonNeumannAlgebra τ htr,vonNeumannTrace τ htr,intoVonNeumann τ htr,
    inferInstance,inferInstance,vonNeumannTrace_one τ htr,vonNeumannTrace_cyclic τ htr,
    vonNeumannTrace_faithful τ htr,vonNeumannTrace_normal τ htr,vonNeumannTrace_into τ htr⟩

end SynchronousBinary.TracialGNS
