import SynchronousBinary.Shared.Projections.ProjectionPairCompletion

/-! Two full pairings with the same negative part give an actual unitary transition. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem pair_transition_unitary (E F A₀ X Y V₀ V₁ : A) (hE : IsStarProjection E)
    (hA : IsSelfAdjoint A₀) (hX : IsSelfAdjoint X) (hEA : E*A₀=A₀) (hEX : E*X=X)
    (hi₀ : star V₀*V₀=E) (hf₀ : V₀*star V₀=F)
    (hi₁ : star V₁*V₁=E) (hf₁ : V₁*star V₁=F)
    (hY₀ : V₀*A₀*star V₀=Y) (hY₁ : V₁*X*star V₁=Y) :
    let U := star V₀*V₁+(1-E)
    star U*U=1 ∧ U*star U=1 ∧ Commute U E ∧
      star U*A₀*U=X ∧ A₀*U=U*X := by
  let T := star V₀*V₁
  let U := T+(1-E)
  have hAE : A₀*E=A₀ := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,hA.star_eq] using congrArg star hEA
  have hXE : X*E=X := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,hX.star_eq] using congrArg star hEX
  have hV₀E : V₀*E=V₀ := by rw [←hi₀]; exact triple_of_initial_projection V₀ (hi₀.symm ▸ hE)
  have hV₁E : V₁*E=V₁ := by rw [←hi₁]; exact triple_of_initial_projection V₁ (hi₁.symm ▸ hE)
  have hFV₀ : F*V₀=V₀ := by rw [←hf₀,mul_assoc,hi₀,hV₀E]
  have hFV₁ : F*V₁=V₁ := by rw [←hf₁,mul_assoc,hi₁,hV₁E]
  have hEV₀ : E*star V₀=star V₀ := by simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hV₀E
  have hEV₁ : E*star V₁=star V₁ := by simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hV₁E
  have hTs : star T=star V₁*V₀ := by simp [T,star_mul]
  have hTE : T*E=T := by dsimp [T]; rw [mul_assoc,hV₁E]
  have hET : E*T=T := by dsimp [T]; rw [←mul_assoc,hEV₀]
  have hTsE : star T*E=star T := by simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hET
  have hETs : E*star T=star T := by simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hTE
  have hTi : star T*T=E := by
    calc
      _=star V₁*(V₀*star V₀)*V₁ := by rw [hTs]; dsimp [T]; noncomm_ring
      _=E := by rw [hf₀,mul_assoc,hFV₁,hi₁]
  have hTf : T*star T=E := by
    calc
      _=star V₀*(V₁*star V₁)*V₀ := by rw [hTs]; dsimp [T]; noncomm_ring
      _=E := by rw [hf₁,mul_assoc,hFV₀,hi₀]
  have hTA : star T*A₀*T=X := by
    calc
      _=star V₁*(V₀*A₀*star V₀)*V₁ := by rw [hTs]; dsimp [T]; noncomm_ring
      _=(star V₁*V₁)*X*(star V₁*V₁) := by rw [hY₀,←hY₁]; noncomm_ring
      _=X := by rw [hi₁,hEX,hXE]
  have hUs : star U=star T+(1-E) := by dsimp [U]; rw [star_add,hE.one_sub.isSelfAdjoint.star_eq]
  have hUi : star U*U=1 := by
    rw [hUs]
    dsimp [U]
    noncomm_ring [hTi,hTE,hET,hTsE,hETs,hE.isIdempotentElem.eq]
  have hUf : U*star U=1 := by
    rw [hUs]
    dsimp [U]
    noncomm_ring [hTf,hTE,hET,hTsE,hETs,hE.isIdempotentElem.eq]
  have hUE : Commute U E := by
    show (T+(1-E))*E=E*(T+(1-E))
    noncomm_ring [hTE,hET,hE.isIdempotentElem.eq]
  have hUA : star U*A₀*U=X := by
    rw [hUs]
    change (star T+(1-E))*A₀*(T+(1-E))=X
    calc
      _=star T*A₀*T := by noncomm_ring [hEA,hAE]
      _=X := hTA
  refine ⟨hUi,hUf,hUE,hUA,?_⟩
  calc
    A₀*U=(U*star U)*A₀*U := by rw [hUf,one_mul]
    _=U*(star U*A₀*U) := by noncomm_ring
    _=U*X := by rw [hUA]

end SynchronousBinary.ProjectionDifference
