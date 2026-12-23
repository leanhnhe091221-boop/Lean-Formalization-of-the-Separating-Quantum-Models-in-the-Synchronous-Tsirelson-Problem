import SynchronousBinary.Definitions.OperatorSupport
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.Projection

/-! Support projections belong to the actual von Neumann algebra, by commutant invariance. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma leftSupport_isProjection (T : H →L[ℂ] H) : IsStarProjection (leftSupport T) :=
  isStarProjection_starProjection

lemma leftSupport_range (T : H →L[ℂ] H) : (leftSupport T).range=T.range.topologicalClosure :=
  Submodule.range_starProjection _

lemma leftSupport_mul (T : H →L[ℂ] H) : leftSupport T*T=T := by
  apply ContinuousLinearMap.ext
  intro u
  apply Submodule.starProjection_eq_self_iff.mpr
  exact T.range.le_topologicalClosure ⟨u,rfl⟩

lemma leftSupport_mem (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) (hT : T∈M) : leftSupport T∈M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff (leftSupport_isProjection T) M).mpr
  intro Y hY
  rw [leftSupport_range]
  apply Submodule.topologicalClosure_mem_invtSubmodule
  rw [Module.End.mem_invtSubmodule]
  rintro z ⟨u,rfl⟩
  refine ⟨Y u,?_⟩
  exact congrArg (fun R : H →L[ℂ] H => R u) ((VonNeumannAlgebra.mem_commutant_iff.mp hY) T hT)

lemma leftSupport_minimal_mul (T P : H →L[ℂ] H) (hP : IsStarProjection P) (hPT : P*T=T) :
    P*leftSupport T=leftSupport T := by
  have hr : T.range ≤ P.range := by
    rintro z ⟨u,rfl⟩
    refine ⟨T u,?_⟩
    exact congrArg (fun R : H →L[ℂ] H => R u) hPT
  have hc : T.range.topologicalClosure ≤ P.range :=
    T.range.topologicalClosure_minimal hr (ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.isIdempotentElem)
  apply ContinuousLinearMap.ext
  intro u
  exact (LinearMap.IsIdempotentElem.mem_range_iff (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP.isIdempotentElem)).mp
    (hc (T.range.topologicalClosure.starProjection_apply_mem u))

lemma leftSupport_minimal (T P : H →L[ℂ] H) (hP : IsStarProjection P) (hPT : P*T=T) :
    leftSupport T ≤ P :=
  ((leftSupport_isProjection T).le_iff_mul_eq_right hP).mpr (leftSupport_minimal_mul T P hP hPT)

lemma leftSupport_mul_right_of_left (T P : H →L[ℂ] H) (hP : IsStarProjection P) (hPT : P*T=T) :
    leftSupport T*P=leftSupport T := by
  have he := congrArg star (leftSupport_minimal_mul T P hP hPT)
  simpa only [star_mul,hP.isSelfAdjoint.star_eq,(leftSupport_isProjection T).isSelfAdjoint.star_eq] using he

lemma leftSupport_zero : leftSupport (0 : H →L[ℂ] H)=0 := by
  apply le_antisymm
  · exact leftSupport_minimal _ _ (IsStarProjection.zero _) (by simp)
  · exact (leftSupport_isProjection _).nonneg

lemma leftSupport_projection (P : H →L[ℂ] H) (hP : IsStarProjection P) : leftSupport P=P := by
  have h₂ := leftSupport_mul_right_of_left P P hP hP.isIdempotentElem.eq
  exact h₂.symm.trans (leftSupport_mul P)

lemma leftSupport_product_right (D T : H →L[ℂ] H) (hD : IsStarProjection D) :
    leftSupport (D*T)*T=D*T := by
  have hd : D*(D*T)=D*T := by rw [← mul_assoc,hD.isIdempotentElem.eq]
  have hs := leftSupport_mul_right_of_left (D*T) D hD hd
  calc
    _ = (leftSupport (D*T)*D)*T := by rw [hs]
    _ = _ := by rw [mul_assoc,leftSupport_mul]

lemma rightSupport_mul (T : H →L[ℂ] H) : T*leftSupport (star T)=T := by
  have he := congrArg star (leftSupport_mul (star T))
  simpa only [star_mul,star_star,(leftSupport_isProjection (star T)).isSelfAdjoint.star_eq] using he

end SynchronousBinary.OperatorSupport
