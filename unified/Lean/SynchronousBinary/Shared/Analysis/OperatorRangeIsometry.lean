import SynchronousBinary.Shared.Traces.OperatorSupport
import Mathlib.Analysis.Normed.Operator.Extend

/-! Isometric factorization through the closed range, without a closed-range assumption. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def closedRangeMap (A : H →L[ℂ] H) : H →ₗ[ℂ] A.range.topologicalClosure :=
  A.toLinearMap.codRestrict _ (fun u => A.range.le_topologicalClosure ⟨u,rfl⟩)

lemma closedRangeMap_dense (A : H →L[ℂ] H) : DenseRange (closedRangeMap A) := by
  exact ((denseRange_inclusion_iff subset_closure).2 Set.Subset.rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

lemma closed_range_isometric_factorization (A T : H →L[ℂ] H)
    (hn : ∀ u, ‖T u‖=‖A u‖) :
    ∃ U : A.range.topologicalClosure →L[ℂ] H,
      (∀ u, U (closedRangeMap A u)=T u) ∧
      (∀ u, ‖U u‖=‖u‖) := by
  let U := T.toLinearMap.extendOfNorm (closedRangeMap A)
  have he : ∀ u, U (closedRangeMap A u)=T u :=
    fun u => LinearMap.extendOfNorm_eq (closedRangeMap_dense A) ⟨1,fun u => by simpa [closedRangeMap] using (hn u).le⟩ u
  refine ⟨U,he,?_⟩
  have hfun : (fun v => ‖U v‖) = (fun v => ‖v‖) :=
    (closedRangeMap_dense A).equalizer (by fun_prop) (by fun_prop) (by
      funext w
      exact (congrArg norm (he w)).trans (hn w))
  exact fun u => congrFun hfun u

lemma range_partial_isometry (A T : H →L[ℂ] H)
    (hn : ∀ u, ‖T u‖=‖A u‖) :
    ∃ V : H →L[ℂ] H,
      V*A=T ∧ star V*V=leftSupport A ∧ V*star V=leftSupport T ∧
      V*leftSupport A=V := by
  obtain ⟨U,he,hi⟩ := closed_range_isometric_factorization A T hn
  let K := A.range.topologicalClosure
  let V : H →L[ℂ] H := U.comp K.orthogonalProjectionOnto
  have hu : U.adjoint.comp U=1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).mp hi
  have hVA : V*A=T := by
    apply ContinuousLinearMap.ext
    intro u
    change U (K.orthogonalProjectionOnto (A u))=T u
    have hp : K.orthogonalProjectionOnto (A u)=closedRangeMap A u :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (closedRangeMap A u)
    rw [hp,he]
  have hVV : star V*V=leftSupport A := by
    change (U.comp K.orthogonalProjectionOnto).adjoint.comp
      (U.comp K.orthogonalProjectionOnto)=K.starProjection
    rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto]
    rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc U.adjoint,hu]
    rfl
  have hVP : V*leftSupport A=V := by
    apply ContinuousLinearMap.ext
    intro u
    change U (K.orthogonalProjectionOnto (K.starProjection u))=U (K.orthogonalProjectionOnto u)
    rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hQU : (leftSupport T).comp U=U := by
    have hf : (fun u => leftSupport T (U u)) = (fun u => U u) :=
      (closedRangeMap_dense A).equalizer (by fun_prop) (by fun_prop) (by
        funext u
        change leftSupport T (U (closedRangeMap A u))=U (closedRangeMap A u)
        rw [he]
        exact congrArg (fun R : H →L[ℂ] H => R u) (leftSupport_mul T))
    exact ContinuousLinearMap.ext (congrFun hf)
  have hQV : leftSupport T*V=V := by
    change (leftSupport T).comp (U.comp K.orthogonalProjectionOnto)=V
    rw [← ContinuousLinearMap.comp_assoc,hQU]
  have hS : IsStarProjection (V*star V) := by
    constructor
    · change (V*star V)*(V*star V)=V*star V
      calc
        _ = (V*(star V*V))*star V := by simp only [mul_assoc]
        _ = _ := by rw [hVV,hVP]
    · simp only [IsSelfAdjoint,star_mul,star_star]
  have hST : (V*star V)*T=T := by
    rw [← hVA]
    calc
      _ = (V*(star V*V))*A := by simp only [mul_assoc]
      _ = V*A := by rw [hVV,hVP]
  have hSQ : V*star V=leftSupport T := by
    apply le_antisymm
    · exact (hS.le_iff_mul_eq_right (leftSupport_isProjection T)).mpr (by rw [← mul_assoc,hQV])
    · exact leftSupport_minimal T _ hS hST
  exact ⟨V,hVA,hVV,hSQ,hVP⟩

end SynchronousBinary.OperatorSupport
