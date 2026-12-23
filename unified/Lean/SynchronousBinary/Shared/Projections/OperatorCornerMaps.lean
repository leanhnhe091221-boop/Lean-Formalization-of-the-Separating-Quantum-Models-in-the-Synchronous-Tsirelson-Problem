import SynchronousBinary.Shared.Projections.OperatorCornerDefinitions
import Mathlib.Tactic.NoncommRing

/-! Extension by zero preserves the non-unital star algebra operations and is
inverse to compression on the supported corner. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K]

@[simp] lemma compress_extend (T : K →L[ℂ] K) : compress K (extend K T)=T := by
  ext x
  simp [compress,extend]

lemma extend_injective : Function.Injective (extend K) :=
  fun _ _ h => by simpa only [compress_extend] using congrArg (compress K) h

lemma extend_compress (a : H →L[ℂ] H) :
    extend K (compress K a)=K.starProjection*a*K.starProjection := by
  ext x
  rfl

@[simp] lemma extend_zero : extend K (0 : K →L[ℂ] K)=0 := by ext x; rfl
@[simp] lemma extend_one : extend K (1 : K →L[ℂ] K)=K.starProjection := by ext x; rfl
@[simp] lemma extend_add (S T : K →L[ℂ] K) : extend K (S+T)=extend K S+extend K T := by
  ext x; rfl
@[simp] lemma extend_smul (c : ℂ) (T : K →L[ℂ] K) : extend K (c • T)=c • extend K T := by
  ext x; rfl
@[simp] lemma extend_mul (S T : K →L[ℂ] K) : extend K (S*T)=extend K S*extend K T := by
  ext x
  simp [extend]
@[simp] lemma extend_star (T : K →L[ℂ] K) : extend K (star T)=star (extend K T) := by
  change K.subtypeL.comp (T.adjoint.comp K.orthogonalProjectionOnto)=
    (K.subtypeL.comp (T.comp K.orthogonalProjectionOnto)).adjoint
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL,Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc]

lemma projection_extend (T : K →L[ℂ] K) : K.starProjection*extend K T=extend K T := by
  rw [←extend_one,←extend_mul,one_mul]
lemma extend_projection (T : K →L[ℂ] K) : extend K T*K.starProjection=extend K T := by
  rw [←extend_one,←extend_mul,mul_one]

lemma extend_compress_supported (a : H →L[ℂ] H)
    (ha : K.starProjection*a=a) (ha' : a*K.starProjection=a) : extend K (compress K a)=a := by
  rw [extend_compress,ha,ha']

lemma extend_compress_commuting (a : H →L[ℂ] H) (ha : Commute K.starProjection a) :
    extend K (compress K a)=a*K.starProjection := by
  rw [extend_compress,ha.eq,mul_assoc,(Submodule.isIdempotentElem_starProjection K).eq]

end SynchronousBinary.OperatorCorner
