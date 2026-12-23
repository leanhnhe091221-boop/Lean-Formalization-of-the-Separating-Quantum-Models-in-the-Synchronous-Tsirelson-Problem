import SynchronousBinary.Shared.Traces.TracialGNSVonNeumannTrace

/-! An arbitrary positive C-star trace extends through its GNS representation to a faithful
trace, normal on projections, on a concrete finite von Neumann algebra. The original trace need not be faithful. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.TracialGNS
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))

lemma vonNeumannTrace_into (a : A) : vonNeumannTrace τ htr (intoVonNeumann τ htr a)=τ a := by
  change inner ℂ (vacuum τ) (τ.gnsStarAlgHom a (vacuum τ))=τ a
  rw [left_vacuum]
  simp [vacuum,PositiveLinearMap.preGNS_inner_def]

lemma vonNeumannTrace_one : vonNeumannTrace τ htr 1=τ 1 := by
  rw [← map_one (intoVonNeumann τ htr),vonNeumannTrace_into]

lemma vonNeumannTrace_faithful (T : (vonNeumannAlgebra τ htr).toStarSubalgebra)
    (hT : vonNeumannTrace τ htr (star T*T)=0) : T=0 :=
  VonNeumannProjection.vectorTrace_faithful _ _ (gns_commutant_vacuum_dense τ htr) T hT

lemma vonNeumannTrace_normal :
    VonNeumannProjection.NormalOnProjections (vonNeumannAlgebra τ htr) (vonNeumannTrace τ htr) :=
  VonNeumannProjection.vectorTrace_normal _ _

lemma intoVonNeumann_injective (hfaith : ∀ a, τ (star a*a)=0 → a=0) :
    Function.Injective (intoVonNeumann τ htr) := by
  intro a b h
  apply left_injective τ hfaith
  exact congrArg (fun T : (vonNeumannAlgebra τ htr).toStarSubalgebra => (T : τ.GNS →L[ℂ] τ.GNS)) h

lemma vonNeumann_isometry_unitary (V : (vonNeumannAlgebra τ htr).toStarSubalgebra) (hV : star V*V=1) : V*star V=1 := by
  have hp : IsStarProjection (V*star V) := by
    constructor
    · change (V*star V)*(V*star V)=V*star V
      calc
        _=V*(star V*V)*star V := by simp only [mul_assoc]
        _=_ := by rw [hV,mul_one]
    · simp only [IsSelfAdjoint,star_mul,star_star]
  have ht : vonNeumannTrace τ htr (1-V*star V)=0 := by
    rw [map_sub,vonNeumannTrace_cyclic τ htr V (star V),hV,sub_self]
  have hz : 1-V*star V=0 := vonNeumannTrace_faithful τ htr _ (by
    rw [hp.one_sub.isSelfAdjoint.star_eq,hp.one_sub.isIdempotentElem.eq,ht])
  exact (sub_eq_zero.mp hz).symm

include htr in
theorem exists_finite_vonNeumann_extension :
    ∃ (M : VonNeumannAlgebra τ.GNS) (ν : M.toStarSubalgebra →ₚ[ℂ] ℂ)
      (π : A →⋆ₐ[ℂ] M.toStarSubalgebra),
      ν 1=τ 1 ∧ (∀ a b, ν (a*b)=ν (b*a)) ∧
      (∀ a, ν (star a*a)=0 → a=0) ∧ VonNeumannProjection.NormalOnProjections M ν ∧
      (∀ V : M.toStarSubalgebra, star V*V=1 → V*star V=1) ∧
      (∀ a, ν (π a)=τ a) ∧ ((∀ a, τ (star a*a)=0 → a=0) → Function.Injective π) :=
  ⟨vonNeumannAlgebra τ htr,vonNeumannTrace τ htr,intoVonNeumann τ htr,
    vonNeumannTrace_one τ htr,vonNeumannTrace_cyclic τ htr,vonNeumannTrace_faithful τ htr,
    vonNeumannTrace_normal τ htr,vonNeumann_isometry_unitary τ htr,
    vonNeumannTrace_into τ htr,intoVonNeumann_injective τ htr⟩

end SynchronousBinary.TracialGNS
