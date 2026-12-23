import SynchronousBinary.Shared.Projections.ProjectionSupportTrace

/-! A projection difference's positive part is a contraction in its actual support. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_part_le_support (M : VonNeumannAlgebra H)
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (p-q)⁺≤support M (p-q)⁺ := by
  let D := p-q
  let E := support M D⁺
  let F := support M D⁻
  have hD : IsSelfAdjoint D := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  have hA : IsSelfAdjoint D⁺ := (CFC.posPart_nonneg D).isSelfAdjoint
  have hE : IsStarProjection E := support_isProjection M D⁺
  have hEA : E*D⁺=D⁺ := support_mul M D⁺
  have hFN : F*D⁻=D⁻ := support_mul M D⁻
  have hEF : E*F=0 := by
    apply Subtype.ext
    exact leftSupport_orthogonal ((D⁺ : M.toStarSubalgebra) : H →L[ℂ] H)
      ((D⁻ : M.toStarSubalgebra) : H →L[ℂ] H) (hA.map M.toStarSubalgebra.subtype)
      (congrArg Subtype.val (CFC.posPart_mul_negPart D))
  have hEN : E*D⁻=0 := by rw [←hFN,←mul_assoc,hEF,zero_mul]
  have hED : E*D=D⁺ := by
    calc
      _=E*(D⁺-D⁻) := by rw [CFC.posPart_sub_negPart D hD]
      _=D⁺ := by rw [mul_sub,hEA,hEN,sub_zero]
  have hDE : D*E=D⁺ := by
    simpa only [star_mul,hD.star_eq,hE.isSelfAdjoint.star_eq,hA.star_eq] using congrArg star hED
  have hD1 : D≤1 := (sub_le_self p hq.nonneg).trans hp.le_one
  have hh := star_left_conjugate_le_conjugate hD1 E
  simpa only [hE.isSelfAdjoint.star_eq,mul_one,hE.isIdempotentElem.eq,mul_assoc,hDE,hEA] using hh

end SynchronousBinary.ProjectionDifference
