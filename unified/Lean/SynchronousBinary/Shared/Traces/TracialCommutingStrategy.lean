import SynchronousBinary.Definitions.CommutingStrategy
import SynchronousBinary.Shared.Traces.TracialGNSRight

/-! The converse direction: GNS left and right multiplication give an actual synchronous
commuting projection strategy with the prescribed trace probabilities. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.CommutingStrategy
open scoped ComplexOrder
variable {ι A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem exists_commuting_strategy (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P : ι → A) (hP : ∀ i, IsStarProjection (P i)) :
    ∃ (Ω : τ.GNS) (E F : ι → τ.GNS →L[ℂ] τ.GNS),
      ‖Ω‖=1 ∧ (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧
      (∀ i j, Commute (E i) (F j)) ∧
      (∀ i a b, a≠b → table E F Ω i i a b=0) ∧
      (∀ i j a b, table E F Ω i j a b=(τ (outcome (P i) a*outcome (P j) b)).re) := by
  let Ω := TracialGNS.vacuum τ
  let E := fun i => τ.gnsStarAlgHom (P i)
  let F := fun i => TracialGNS.rightRepresentation τ htr (MulOpposite.op (P i))
  have hp (i j : ι) (a b : Bool) :
      table E F Ω i j a b=(τ (outcome (P i) a*outcome (P j) b)).re := by
    have he : outcome (E i) a=τ.gnsStarAlgHom (outcome (P i) a) := by
      cases a <;> simp [outcome,E,map_sub]
    have hf : outcome (F j) b=TracialGNS.rightRepresentation τ htr (MulOpposite.op (outcome (P j) b)) := by
      cases b <;> simp [outcome,F,map_sub]
    unfold table
    rw [he,hf]
    exact congrArg Complex.re (TracialGNS.vacuum_inner_left_right τ htr _ _)
  refine ⟨Ω,E,F,TracialGNS.vacuum_norm τ hτ,(fun i => (hP i).map τ.gnsStarAlgHom),?_,
    (fun i j => TracialGNS.left_right_commute τ htr _ _),?_,hp⟩
  · intro i
    apply IsStarProjection.map _ (TracialGNS.rightRepresentation τ htr)
    constructor
    · change MulOpposite.op (P i)*MulOpposite.op (P i)=MulOpposite.op (P i)
      rw [← MulOpposite.op_mul,(hP i).isIdempotentElem.eq]
    · change star (MulOpposite.op (P i))=MulOpposite.op (P i)
      rw [← MulOpposite.op_star,(hP i).isSelfAdjoint.star_eq]
  · intro i a b hab
    rw [hp]
    cases a <;> cases b <;> simp_all [outcome,mul_sub,sub_mul,(hP i).isIdempotentElem.eq]

end SynchronousBinary.CommutingStrategy
