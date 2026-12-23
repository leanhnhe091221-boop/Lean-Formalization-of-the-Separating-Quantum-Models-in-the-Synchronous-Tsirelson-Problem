import SynchronousBinary.Definitions.Factor
import SynchronousBinary.Shared.Traces.VonNeumannPolarIntertwining

/-! Scalar center implies every nonzero corner connects to every other nonzero
corner. The connecting partial isometry is constructed by polar decomposition. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannFactor
open scoped ComplexOrder
open OperatorSupport VonNeumannOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma central_projection_zero_or_one (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (P : M.toStarSubalgebra) (hP : IsStarProjection P) (hc : ∀ a, Commute P a) : P=0 ∨ P=1 := by
  obtain ⟨c,hc⟩ := hfactor P hc
  by_cases h1 : (1 : M.toStarSubalgebra)=0
  · left
    calc
      P=P*1 := (mul_one P).symm
      _=0 := by rw [h1,mul_zero]
  · have he : (c*c-c) • (1 : M.toStarSubalgebra)=0 := by
      have hm : (c • (1 : M.toStarSubalgebra))*(c • 1)=(c*c) • (1 : M.toStarSubalgebra) := by
        rw [smul_mul_smul_comm,mul_one]
      rw [sub_smul,←hm,←hc,hP.isIdempotentElem.eq,sub_self]
    have hec : c*c=c := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right h1)
    have hz : c*(c-1)=0 := by rw [mul_sub,mul_one,hec,sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · left; simpa only [h,zero_smul] using hc
    · right; simpa only [sub_eq_zero.mp h,one_smul] using hc

set_option maxHeartbeats 1000000 in
theorem nonzero_product (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (P Q : M.toStarSubalgebra) (hP : P≠0) (hQ : Q≠0) :
    ∃ X : M.toStarSubalgebra, P*X*Q≠0 := by
  let K₀ : Submodule ℂ H := ⨆ A : M.toStarSubalgebra, ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range
  let K := K₀.topologicalClosure
  have hinv (Y : H →L[ℂ] H) (hY : Y∈M) : K∈Module.End.invtSubmodule Y.toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rw [Module.End.mem_invtSubmodule]
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    let B : M.toStarSubalgebra := ⟨Y,hY⟩*A
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) B)
    refine ⟨v,?_⟩
    exact congrArg (fun T : H →L[ℂ] H => T v)
      (show ((B*Q : M.toStarSubalgebra) : H →L[ℂ] H)=Y*((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) from mul_assoc Y _ _)
  have hcinv (Y : H →L[ℂ] H) (hY : Y∈M.commutant) : K∈Module.End.invtSubmodule Y.toLinearMap := by
    apply Submodule.topologicalClosure_mem_invtSubmodule
    rw [Module.End.mem_invtSubmodule]
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) A)
    refine ⟨Y v,?_⟩
    exact congrArg (fun T : H →L[ℂ] H => T v)
      ((VonNeumannAlgebra.mem_commutant_iff.mp hY) ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) (A*Q).property)
  have hZm : K.starProjection∈M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
    intro Y hY
    rw [Submodule.range_starProjection]
    exact hcinv Y hY
  have hZc : K.starProjection∈M.commutant := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M.commutant).mpr
    intro Y hY
    rw [Submodule.range_starProjection]
    exact hinv Y (by simpa only [M.commutant_commutant] using hY)
  let Z : M.toStarSubalgebra := ⟨K.starProjection,hZm⟩
  have hZ : IsStarProjection Z := by
    constructor <;> apply Subtype.ext
    · exact (isStarProjection_starProjection (U:=K)).isIdempotentElem.eq
    · exact (isStarProjection_starProjection (U:=K)).isSelfAdjoint.star_eq
  have hcentral : ∀ A : M.toStarSubalgebra, Commute Z A := by
    intro A
    apply Subtype.ext
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp hZc) (A : H →L[ℂ] H) A.property).symm
  have hZQ : Z*Q=Q := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    apply Submodule.starProjection_eq_self_iff.mpr
    apply K₀.le_topologicalClosure
    apply (le_iSup (fun A : M.toStarSubalgebra => ((A*Q : M.toStarSubalgebra) : H →L[ℂ] H).range) 1)
    exact ⟨u,by simp⟩
  have hZ1 : Z=1 := (central_projection_zero_or_one M hfactor Z hZ hcentral).resolve_left (by
    intro hz
    apply hQ
    simpa only [hz,zero_mul] using hZQ.symm)
  by_contra h
  push_neg at h
  have hK : K≤(P : H →L[ℂ] H).ker := by
    apply K₀.topologicalClosure_minimal _ (P : H →L[ℂ] H).isClosed_ker
    apply iSup_le
    intro A
    rintro u ⟨v,rfl⟩
    change (P : H →L[ℂ] H) (((A*Q : M.toStarSubalgebra) : H →L[ℂ] H) v)=0
    have hz : P*(A*Q)=0 := by rw [←mul_assoc,h A]
    exact congrArg (fun T : M.toStarSubalgebra => (T : H →L[ℂ] H) v) hz
  have hPZ : P*Z=0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    exact hK (K.starProjection_apply_mem u)
  exact hP (by simpa only [hZ1,mul_one] using hPZ)

theorem nonzero_corner_partial_isometry (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (P Q : M.toStarSubalgebra) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hP0 : P≠0) (hQ0 : Q≠0) :
    ∃ V : M.toStarSubalgebra, V≠0 ∧ IsStarProjection (star V*V) ∧
      IsStarProjection (V*star V) ∧ star V*V≤Q ∧ V*star V≤P ∧ V*(star V*V)=V := by
  obtain ⟨X,hX⟩ := nonzero_product M hfactor P Q hP0 hQ0
  let T := P*X*Q
  obtain ⟨V,hVa,hVi,hVf,hVP⟩ := polar_supported M T
  have hTQ : T*Q=T := by dsimp only [T]; rw [mul_assoc,hQ.isIdempotentElem.eq]
  have hPT : P*T=T := by dsimp only [T]; rw [←mul_assoc,←mul_assoc,hP.isIdempotentElem.eq]
  have hQs : Q*star T=star T := by
    simpa only [star_mul,hQ.isSelfAdjoint.star_eq] using congrArg star hTQ
  refine ⟨V,?_,hVi.symm ▸ support_isProjection M (star T),hVf.symm ▸ support_isProjection M T,?_,?_,?_⟩
  · intro hv
    apply hX
    exact hVa.symm.trans (by rw [hv,zero_mul])
  · rw [hVi]
    exact leftSupport_minimal (star (T : H →L[ℂ] H)) (Q : H →L[ℂ] H)
      (hQ.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hQs)
  · rw [hVf]
    exact leftSupport_minimal (T : H →L[ℂ] H) (P : H →L[ℂ] H)
      (hP.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hPT)
  · rwa [hVi]

end SynchronousBinary.VonNeumannFactor
