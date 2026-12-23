import SynchronousBinary.Shared.Traces.VonNeumannCorner
import SynchronousBinary.Shared.Projections.ProjectionCornerDefinitions

/-! The actual algebraic projection corner is star-isomorphic to its concrete
von Neumann representation on the projection range. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.OperatorCorner
open ProjectionCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem corner_representation_on (M : VonNeumannAlgebra H)
    (L : M.toStarSubalgebra) (hL : IsStarProjection L)
    (K : Submodule ℂ H) [CompleteSpace K] (hKL : K.starProjection=(L:H →L[ℂ] H)) :
    ∃ (N : VonNeumannAlgebra K) (Ψ : Corner L hL ≃⋆ₐ[ℂ] N.toStarSubalgebra),
      ∀ a, extend K (Ψ a:K →L[ℂ] K)=((a:M.toStarSubalgebra):H →L[ℂ] H) := by
  have hK : K.starProjection∈M := hKL.symm ▸ L.property
  let N := algebra M K hK
  have haL (a : Corner L hL) : K.starProjection*((a:M.toStarSubalgebra):H →L[ℂ] H)=a := by
    rw [hKL]
    exact congrArg (fun x : M.toStarSubalgebra => (x:H →L[ℂ] H)) (corner_left L hL a)
  have haR (a : Corner L hL) : ((a:M.toStarSubalgebra):H →L[ℂ] H)*K.starProjection=a := by
    rw [hKL]
    exact congrArg (fun x : M.toStarSubalgebra => (x:H →L[ℂ] H)) (corner_right L hL a)
  let C : Corner L hL → N.toStarSubalgebra := fun a =>
    ⟨compress K ((a:M.toStarSubalgebra):H →L[ℂ] H),by
      change extend K (compress K ((a:M.toStarSubalgebra):H →L[ℂ] H))∈M
      rw [extend_compress_supported K _ (haL a) (haR a)]
      exact (a:M.toStarSubalgebra).property⟩
  have hC (a : Corner L hL) : extend K (C a:K →L[ℂ] K)=((a:M.toStarSubalgebra):H →L[ℂ] H) :=
    extend_compress_supported K _ (haL a) (haR a)
  let D : N.toStarSubalgebra → Corner L hL := fun t =>
    ⟨⟨extend K (t:K →L[ℂ] K),t.property⟩,
      (Subsemigroup.mem_corner_iff hL.isIdempotentElem).mpr ⟨by
        apply Subtype.ext
        change (L:H →L[ℂ] H)*extend K (t:K →L[ℂ] K)=_
        rw [←hKL,projection_extend],by
        apply Subtype.ext
        change extend K (t:K →L[ℂ] K)*(L:H →L[ℂ] H)=_
        rw [←hKL,extend_projection]⟩⟩
  let Ψ : Corner L hL ≃⋆ₐ[ℂ] N.toStarSubalgebra :=
    { toFun := C
      invFun := D
      left_inv := by
        intro a
        apply Subtype.ext
        apply Subtype.ext
        exact hC a
      right_inv := by
        intro t
        apply Subtype.ext
        apply extend_injective K
        exact hC (D t)
      map_add' := by
        intro a b
        apply Subtype.ext
        apply extend_injective K
        change extend K (C (a+b):K →L[ℂ] K)=extend K ((C a:K →L[ℂ] K)+(C b:K →L[ℂ] K))
        rw [extend_add,hC,hC,hC]
        rfl
      map_mul' := by
        intro a b
        apply Subtype.ext
        apply extend_injective K
        change extend K (C (a*b):K →L[ℂ] K)=extend K ((C a:K →L[ℂ] K)*(C b:K →L[ℂ] K))
        rw [extend_mul,hC,hC,hC]
        rfl
      map_smul' := by
        intro c a
        apply Subtype.ext
        apply extend_injective K
        change extend K (C (c • a):K →L[ℂ] K)=extend K (c • (C a:K →L[ℂ] K))
        rw [extend_smul,hC,hC]
        rfl
      map_star' := by
        intro a
        apply Subtype.ext
        apply extend_injective K
        change extend K (C (star a):K →L[ℂ] K)=extend K (star (C a:K →L[ℂ] K))
        rw [extend_star,hC,hC]
        rfl }
  exact ⟨N,Ψ,hC⟩

theorem exists_von_neumann_corner (M : VonNeumannAlgebra H)
    (L : M.toStarSubalgebra) (hL : IsStarProjection L) :
    let K := (L:H →L[ℂ] H).range.topologicalClosure
    ∃ (N : VonNeumannAlgebra K) (Ψ : Corner L hL ≃⋆ₐ[ℂ] N.toStarSubalgebra),
      K.starProjection=(L:H →L[ℂ] H) ∧
      ∀ a, extend K (Ψ a:K →L[ℂ] K)=((a:M.toStarSubalgebra):H →L[ℂ] H) := by
  let K := (L:H →L[ℂ] H).range.topologicalClosure
  have hLp : IsStarProjection (L:H →L[ℂ] H) := by
    constructor
    · exact congrArg (fun x : M.toStarSubalgebra => (x:H →L[ℂ] H)) hL.isIdempotentElem.eq
    · exact congrArg (fun x : M.toStarSubalgebra => (x:H →L[ℂ] H)) hL.isSelfAdjoint.star_eq
  have hKL : K.starProjection=(L:H →L[ℂ] H) := OperatorSupport.leftSupport_projection _ hLp
  obtain ⟨N,Ψ,hΨ⟩ := corner_representation_on M L hL K hKL
  exact ⟨N,Ψ,hKL,hΨ⟩

end SynchronousBinary.OperatorCorner
