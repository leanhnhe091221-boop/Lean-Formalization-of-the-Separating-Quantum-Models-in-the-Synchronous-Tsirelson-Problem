import SynchronousBinary.Shared.Traces.VonNeumannProductSupports
import SynchronousBinary.Shared.Projections.ProjectionTraceIdentities

/-! An explicitly constructed product-range projection and the error identity for its same-trace enlargements.
The existence of an enlargement of prescribed trace is not asserted here. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorSupport
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
theorem range_replacement (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ X Y, τ (X*Y)=τ (Y*X))
    (D G : M.toStarSubalgebra) (hD : IsStarProjection D) (hG : IsStarProjection G) :
    ∃ R : M.toStarSubalgebra,
      (R : H →L[ℂ] H)=leftSupport ((D : H →L[ℂ] H)*(G : H →L[ℂ] H)) ∧
      IsStarProjection R ∧ R≤D ∧ R*G=D*G ∧
      (R : H →L[ℂ] H).range=((D : H →L[ℂ] H)*(G : H →L[ℂ] H)).range.topologicalClosure ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → E*(D*G)=D*G → R≤E) ∧
      (∀ E : M.toStarSubalgebra, IsStarProjection E → R≤E → E≤D → τ E=τ G →
        E*G=D*G ∧ (Real.sqrt (τ (star (G-E)*(G-E))).re)^2=2*(τ ((1-D)*G)).re) := by
  let T : H →L[ℂ] H := (D : H →L[ℂ] H)*(G : H →L[ℂ] H)
  have ht : T∈M := M.mul_mem D.property G.property
  let R : M.toStarSubalgebra := ⟨leftSupport T,leftSupport_mem M T ht⟩
  have hd : IsStarProjection (D : H →L[ℂ] H) := hD.map M.toStarSubalgebra.subtype
  have hr : IsStarProjection R := by
    constructor <;> apply Subtype.ext
    · exact (leftSupport_isProjection T).isIdempotentElem.eq
    · exact (leftSupport_isProjection T).isSelfAdjoint.star_eq
  have hrd : R≤D := leftSupport_minimal T D hd (by dsimp [T]; rw [← mul_assoc,hd.isIdempotentElem.eq])
  have hrg : R*G=D*G := by
    apply Subtype.ext
    change leftSupport T*(G : H →L[ℂ] H)=T
    exact leftSupport_product_right (D : H →L[ℂ] H) (G : H →L[ℂ] H) hd
  refine ⟨R,rfl,hr,hrd,hrg,leftSupport_range T,?_,?_⟩
  · intro E hE he
    apply leftSupport_minimal T E (hE.map M.toStarSubalgebra.subtype)
    exact congrArg (fun Z : M.toStarSubalgebra => (Z : H →L[ℂ] H)) he
  · intro E hE hlo hhi htrace
    have heg : E*G=D*G := by
      apply Subtype.ext
      exact enlarged_support_product (D : H →L[ℂ] H) (G : H →L[ℂ] H) (E : H →L[ℂ] H)
        hd (hE.map M.toStarSubalgebra.subtype) hlo hhi
    refine ⟨heg,?_⟩
    have he := OperatorTrace.same_trace_supported_rounding τ.toLinearMap.toAddMonoidHom htr G E D hG hE htrace heg
    change τ (star (G-E)*(G-E))=2*τ ((1-D)*G) at he
    rw [Real.sq_sqrt (OperatorTrace.trace_square_nonneg M.toStarSubalgebra τ (G-E)),he]
    simp

end SynchronousBinary.OperatorSupport
