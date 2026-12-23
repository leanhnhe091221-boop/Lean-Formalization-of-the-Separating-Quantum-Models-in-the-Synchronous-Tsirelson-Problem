import SynchronousBinary.Shared.Traces.OperatorSupport

/-! Actual suprema of projections in a concrete von Neumann algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Projection (M : VonNeumannAlgebra H) := {P : M.toStarSubalgebra // IsStarProjection P}

abbrev joinSpace (M : VonNeumannAlgebra H) (s : Set (Projection M)) : Submodule ℂ H :=
  (⨆ P : s, (P.val.val : H →L[ℂ] H).range).topologicalClosure

lemma join_mem (M : VonNeumannAlgebra H) (s : Set (Projection M)) : (joinSpace M s).starProjection∈M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
  intro Y hY
  rw [Submodule.range_starProjection]
  apply Submodule.topologicalClosure_mem_invtSubmodule
  rw [Module.End.mem_invtSubmodule]
  apply iSup_le
  intro P
  have hp := (VonNeumannAlgebra.IsStarProjection.mem_iff
    (P.val.property.map M.toStarSubalgebra.subtype) M).mp P.val.val.property Y hY
  exact hp.trans (Submodule.comap_mono (le_iSup _ P))

def join (M : VonNeumannAlgebra H) (s : Set (Projection M)) : Projection M :=
  ⟨⟨(joinSpace M s).starProjection,join_mem M s⟩, by
    constructor <;> apply Subtype.ext
    · exact (isStarProjection_starProjection (U := joinSpace M s)).isIdempotentElem.eq
    · exact (isStarProjection_starProjection (U := joinSpace M s)).isSelfAdjoint.star_eq⟩

lemma le_join (M : VonNeumannAlgebra H) (s : Set (Projection M)) (P : Projection M) (hP : P∈s) :
    P≤join M s := by
  change (P.val : H →L[ℂ] H)≤(joinSpace M s).starProjection
  apply ((P.property.map M.toStarSubalgebra.subtype).le_iff_mul_eq_right
    isStarProjection_starProjection).mpr
  apply ContinuousLinearMap.ext
  intro u
  apply Submodule.starProjection_eq_self_iff.mpr
  exact (⨆ Q : s, (Q.val.val : H →L[ℂ] H).range).le_topologicalClosure (by
    exact (le_iSup (fun Q : s => (Q.val.val : H →L[ℂ] H).range) ⟨P,hP⟩) ⟨u,rfl⟩)

lemma join_le (M : VonNeumannAlgebra H) (s : Set (Projection M)) (P : Projection M)
    (hP : ∀ Q∈s, Q≤P) : join M s≤P := by
  have hr : (⨆ Q : s, (Q.val.val : H →L[ℂ] H).range)≤(P.val : H →L[ℂ] H).range := by
    apply iSup_le
    intro Q
    have he := ((Q.val.property.map M.toStarSubalgebra.subtype).le_iff_mul_eq_right
      (P.property.map M.toStarSubalgebra.subtype)).mp (hP Q.val Q.property)
    rintro u ⟨v,rfl⟩
    exact ⟨(Q.val.val : H →L[ℂ] H) v,congrArg (fun R : H →L[ℂ] H => R v) he⟩
  have hc : joinSpace M s≤(P.val : H →L[ℂ] H).range :=
    Submodule.topologicalClosure_minimal _ hr
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range (P.property.map M.toStarSubalgebra.subtype).isIdempotentElem)
  change (joinSpace M s).starProjection≤(P.val : H →L[ℂ] H)
  apply (isStarProjection_starProjection.le_iff_mul_eq_right (P.property.map M.toStarSubalgebra.subtype)).mpr
  apply ContinuousLinearMap.ext
  intro u
  exact (LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap (P.property.map M.toStarSubalgebra.subtype).isIdempotentElem)).mp
      (hc ((joinSpace M s).starProjection_apply_mem u))

end SynchronousBinary.VonNeumannProjection
