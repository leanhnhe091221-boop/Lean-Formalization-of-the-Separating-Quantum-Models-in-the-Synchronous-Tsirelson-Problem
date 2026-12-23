import SynchronousBinary.Shared.Analysis.OperatorPolarDecomposition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Order, orthogonality and intertwining for actual closed-range supports. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorSupport
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma leftSupport_intertwine (S A B : H →L[ℂ] H) (hS : IsSelfAdjoint S)
    (hSA : S*A=B*S) (hSB : S*B=A*S) :
    S*leftSupport A=leftSupport B*S := by
  have step (A B : H →L[ℂ] H) (h : S*A=B*S) :
      leftSupport B*S*leftSupport A=S*leftSupport A := by
    have hz : (leftSupport B*S-S)*A=0 := by
      rw [sub_mul,mul_assoc,h,←mul_assoc,leftSupport_mul,sub_self]
    have he := mul_support_zero _ _ hz
    rwa [sub_mul,sub_eq_zero] at he
  have h₁ := step A B hSA
  have h₂ := congrArg star (step B A hSB)
  simp only [star_mul,hS.star_eq,(leftSupport_isProjection A).isSelfAdjoint.star_eq,
    (leftSupport_isProjection B).isSelfAdjoint.star_eq] at h₂
  rw [←mul_assoc] at h₂
  exact h₁.symm.trans h₂

lemma leftSupport_orthogonal (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hAB : A*B=0) : leftSupport A*leftSupport B=0 := by
  have h := congrArg star (mul_support_zero A B hAB)
  simp only [star_mul,hA.star_eq,(leftSupport_isProjection B).isSelfAdjoint.star_eq,star_zero] at h
  have he := congrArg star (mul_support_zero (leftSupport B) A h)
  simpa only [star_mul,(leftSupport_isProjection A).isSelfAdjoint.star_eq,
    (leftSupport_isProjection B).isSelfAdjoint.star_eq,star_zero] using he

lemma supported_of_nonneg_le (A B E : H →L[ℂ] H) (ha : 0≤A)
    (hab : A≤B) (he : IsStarProjection E) (heb : E*B=B) : E*A=A := by
  let Q := 1-E
  have hq : IsSelfAdjoint Q := (IsSelfAdjoint.one _).sub he.isSelfAdjoint
  have hqb : Q*B=0 := by simp only [Q,sub_mul,one_mul,heb,sub_self]
  have hzero : star Q*A*Q=0 := le_antisymm
    (by simpa only [hq.star_eq,hqb,zero_mul] using star_left_conjugate_le_conjugate hab Q)
    (star_left_conjugate_nonneg ha Q)
  have hs : CFC.sqrt A*Q=0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul,(CFC.sqrt_nonneg A).isSelfAdjoint.star_eq,mul_assoc,
      ←mul_assoc (CFC.sqrt A),CFC.sqrt_mul_sqrt_self A ha,←mul_assoc,hzero]
  have haq : A*Q=0 := by
    rw [←CFC.sqrt_mul_sqrt_self A ha,mul_assoc,hs,mul_zero]
  have hqa := congrArg star haq
  simp only [star_mul,hq.star_eq,ha.isSelfAdjoint.star_eq,star_zero] at hqa
  simpa only [Q,sub_mul,one_mul,sub_eq_zero,eq_comm] using hqa

lemma leftSupport_mono (A B : H →L[ℂ] H) (ha : 0≤A) (hab : A≤B) :
    leftSupport A≤leftSupport B :=
  leftSupport_minimal A _ (leftSupport_isProjection B)
    (supported_of_nonneg_le A B _ ha hab (leftSupport_isProjection B) (leftSupport_mul B))

end SynchronousBinary.OperatorSupport
