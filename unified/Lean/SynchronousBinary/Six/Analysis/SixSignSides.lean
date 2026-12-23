import SynchronousBinary.Six.Geometry.SixPairRelations

/-! Positive and negative supports of an invertible self-adjoint operator. These
are supports in the given von Neumann algebra, not auxiliary diagonal spaces. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder OperatorSupport ProjectionDifference
open scoped ComplexOrder CStarAlgebra Ring
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Sides (h : A) where
  E : A
  F : A
  eproj : IsStarProjection E
  fproj : IsStarProjection F
  sum : E+F=1
  orth : E*F=0
  eH : E*h=h⁺
  fH : F*h= -h⁻
  eR : E*CFC.abs h=h⁺
  fR : F*CFC.abs h=h⁻

namespace Sides
variable {h : A} (D : Sides h)
lemma orth' : D.F*D.E=0 := by simpa only [star_mul,D.eproj.isSelfAdjoint.star_eq,D.fproj.isSelfAdjoint.star_eq,star_zero] using congrArg star D.orth
lemma He (sh : IsSelfAdjoint h) : h*D.E=h⁺ := by simpa only [star_mul,D.eproj.isSelfAdjoint.star_eq,sh.star_eq,(CFC.posPart_nonneg h).isSelfAdjoint.star_eq] using congrArg star D.eH
lemma Hf (sh : IsSelfAdjoint h) : h*D.F= -h⁻ := by simpa only [star_mul,D.fproj.isSelfAdjoint.star_eq,sh.star_eq,star_neg,(CFC.negPart_nonneg h).isSelfAdjoint.star_eq] using congrArg star D.fH
lemma Re : CFC.abs h*D.E=h⁺ := by simpa only [star_mul,D.eproj.isSelfAdjoint.star_eq,(CFC.abs_nonneg h).isSelfAdjoint.star_eq,(CFC.posPart_nonneg h).isSelfAdjoint.star_eq] using congrArg star D.eR
lemma Rf : CFC.abs h*D.F=h⁻ := by simpa only [star_mul,D.fproj.isSelfAdjoint.star_eq,(CFC.abs_nonneg h).isSelfAdjoint.star_eq,(CFC.negPart_nonneg h).isSelfAdjoint.star_eq] using congrArg star D.fR
lemma eComm (sh : IsSelfAdjoint h) : Commute D.E h := D.eH.trans (D.He sh).symm
lemma fComm (sh : IsSelfAdjoint h) : Commute D.F h := D.fH.trans (D.Hf sh).symm
lemma ePos : D.E*h⁺=h⁺ := by calc _=D.E*(D.E*CFC.abs h) := by rw [D.eR]
                                   _=_ := by rw [←mul_assoc,D.eproj.isIdempotentElem.eq,D.eR]
lemma fNeg : D.F*h⁻=h⁻ := by calc _=D.F*(D.F*CFC.abs h) := by rw [D.fR]
                                   _=_ := by rw [←mul_assoc,D.fproj.isIdempotentElem.eq,D.fR]
lemma bounds {d : ℝ} (lo : d • (1:A) ≤ CFC.abs h) (hi : CFC.abs h≤1) : d • D.E ≤ h⁺ ∧ h⁺ ≤ D.E ∧ d • D.F ≤ h⁻ ∧ h⁻ ≤ D.F := by
  have part (p x : A) (hp : IsStarProjection p) (eq : CFC.abs h*p=x) (fix : p*x=x) : d • p ≤ x ∧ x ≤ p := by
    have low := star_left_conjugate_le_conjugate lo p
    have high := star_left_conjugate_le_conjugate hi p
    simpa only [hp.isSelfAdjoint.star_eq,mul_smul_comm,mul_one,smul_mul_assoc,hp.isIdempotentElem.eq,
      mul_assoc p (CFC.abs h),eq,fix] using And.intro low high
  obtain ⟨le,ge⟩ := part _ _ D.eproj D.Re D.ePos
  exact ⟨le,ge,part _ _ D.fproj D.Rf D.fNeg⟩
end Sides

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def signSides (M : VonNeumannAlgebra V) (h : M.toStarSubalgebra) (sh : IsSelfAdjoint h) (hu : IsUnit h) : Sides h := by
  let E := support M h⁺; let F := support M h⁻
  have he : IsStarProjection E := support_isProjection M _
  have hf : IsStarProjection F := support_isProjection M _
  have ef : E*F=0 := by
    apply Subtype.ext
    exact leftSupport_orthogonal _ _ ((CFC.posPart_nonneg h).isSelfAdjoint.map M.toStarSubalgebra.subtype) (congrArg Subtype.val (CFC.posPart_mul_negPart h))
  have fe : F*E=0 := by simpa only [star_mul,he.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq,star_zero] using congrArg star ef
  have ep : E*h⁺=h⁺ := support_mul M _
  have fn' : F*h⁻=h⁻ := support_mul M _
  have en : E*h⁻=0 := by rw [← fn',←mul_assoc,ef,zero_mul]
  have fp : F*h⁺=0 := by rw [← ep,←mul_assoc,fe,zero_mul]
  have eh : E*h=h⁺ := by nth_rw 1 [← CFC.posPart_sub_negPart h sh]; rw [mul_sub,ep,en,sub_zero]
  have fh : F*h= -h⁻ := by nth_rw 1 [← CFC.posPart_sub_negPart h sh]; rw [mul_sub,fp,fn',zero_sub]
  have sum : (E+F)*h=h := by rw [add_mul,eh,fh,←sub_eq_add_neg,CFC.posPart_sub_negPart h sh]
  refine ⟨E,F,he,hf,?_,ef,eh,fh,?_,?_⟩
  · have eq := congrArg (· * h⁻¹ʳ) sum
    rwa [mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one] at eq
  · rw [← CFC.posPart_add_negPart h sh,mul_add,ep,en,add_zero]
  · rw [← CFC.posPart_add_negPart h sh,mul_add,fp,fn',zero_add]

section Intertwine
variable {h : A} (sh : IsSelfAdjoint h) (hu : IsUnit h)

include sh in
lemma commute_abs_of_anti {z : A} (hz : z*h= -(h*z)) : Commute (CFC.abs h) z := by
  have c : Commute (h*h) z := by change h*h*z=z*(h*h); rw [←mul_assoc z h h,hz,neg_mul,mul_assoc h z h,hz,mul_neg,neg_neg,mul_assoc]
  change Commute (CFC.sqrt (star h*h)) z
  rw [sh.star_eq]; exact c.cfcₙ_nnreal NNReal.sqrt

include sh hu in
lemma anti_swaps_sides (D : Sides h) {z : A} (hz : z*h= -(h*z)) : z*D.E=D.F*z ∧ z*D.F=D.E*z := by
  let R := CFC.abs h
  have R2 : R^2=h^2 := by rw [CFC.abs_sq,sh.star_eq,sq]
  have ur := (isUnit_pow_iff (by decide : 2≠0)).mp (R2 ▸ hu.pow 2 : IsUnit (R^2))
  have com : R*z=z*R := (commute_abs_of_anti sh hz).eq
  have s := parts_intertwine h z sh hz (commute_abs_of_anti sh hz)
  have cancel (x y : A) (e : x*R=y*R) : x=y := by
    have eq := congrArg (· * R⁻¹ʳ) e
    simpa only [mul_assoc,Ring.mul_inverse_cancel _ ur,mul_one] using eq
  constructor
  · apply cancel; calc z*D.E*R = z*h⁺ := by rw [mul_assoc,D.eR]
                       _ = D.F*z*R := by rw [s.1,← D.fR,mul_assoc,com,mul_assoc]
  · apply cancel; calc z*D.F*R = z*h⁻ := by rw [mul_assoc,D.fR]
                       _ = D.E*z*R := by rw [s.2,← D.eR,mul_assoc,com,mul_assoc]
end Intertwine

end SynchronousBinary.Six.Front
