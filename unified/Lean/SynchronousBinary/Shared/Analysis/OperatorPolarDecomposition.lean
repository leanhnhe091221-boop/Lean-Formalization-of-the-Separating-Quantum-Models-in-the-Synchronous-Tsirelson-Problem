import SynchronousBinary.Shared.Analysis.OperatorRangeIsometry
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! Polar decomposition inside the actual double commutant von Neumann algebra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma abs_apply_norm (T : H →L[ℂ] H) (u : H) : ‖CFC.abs T u‖=‖T u‖ := by
  have h : inner ℂ (CFC.abs T u) (CFC.abs T u)=inner ℂ (T u) (T u) := by
    rw [← (CFC.abs T).adjoint_inner_left,← T.adjoint_inner_left]
    change inner ℂ ((star (CFC.abs T)*CFC.abs T) u) u=inner ℂ ((star T*T) u) u
    rw [(CFC.abs_nonneg T).isSelfAdjoint.star_eq,CFC.abs_mul_abs]
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hr : ‖CFC.abs T u‖^2=‖T u‖^2 := by exact_mod_cast h
  nlinarith [norm_nonneg (CFC.abs T u),norm_nonneg (T u)]

lemma abs_support (T : H →L[ℂ] H) : leftSupport (CFC.abs T)=leftSupport (star T) := by
  have hk : (CFC.abs T).ker=T.ker := by
    ext u
    change CFC.abs T u=0 ↔ T u=0
    constructor
    · intro h
      apply norm_eq_zero.mp
      rw [← abs_apply_norm T u,h,norm_zero]
    · intro h
      apply norm_eq_zero.mp
      rw [abs_apply_norm T u,h,norm_zero]
  have ha : (CFC.abs T).adjoint=CFC.abs T := (CFC.abs_nonneg T).isSelfAdjoint.star_eq
  have hr : (CFC.abs T).range.topologicalClosure=(star T).range.topologicalClosure := by
    rw [← ha,← ContinuousLinearMap.orthogonal_ker,hk]
    exact T.orthogonal_ker
  unfold leftSupport
  congr 1

lemma abs_mem (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) (hT : T∈M) : CFC.abs T∈M := by
  rw [← M.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Y hY
  have ht : Commute T Y := VonNeumannAlgebra.mem_commutant_iff.mp hY T hT
  have hts : Commute T (star Y) := VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hY) T hT
  exact (ht.cfcAbs_left hts).symm.eq

lemma mul_support_zero (B A : H →L[ℂ] H) (h : B*A=0) : B*leftSupport A=0 := by
  have hr : A.range≤B.ker := by
    rintro u ⟨v,rfl⟩
    exact congrArg (fun R : H →L[ℂ] H => R v) h
  have hc : A.range.topologicalClosure≤B.ker :=
    A.range.topologicalClosure_minimal hr B.isClosed_ker
  apply ContinuousLinearMap.ext
  intro u
  exact hc (A.range.topologicalClosure.starProjection_apply_mem u)

lemma factorization_mem (M : VonNeumannAlgebra H) (A T V : H →L[ℂ] H)
    (hA : A∈M) (hT : T∈M) (hVA : V*A=T) (hVP : V*leftSupport A=V) : V∈M := by
  rw [← M.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Y hY
  have hAY := VonNeumannAlgebra.mem_commutant_iff.mp hY A hA
  have hTY := VonNeumannAlgebra.mem_commutant_iff.mp hY T hT
  have hPY := VonNeumannAlgebra.mem_commutant_iff.mp hY (leftSupport A) (leftSupport_mem M A hA)
  have hz : (V*Y-Y*V)*A=0 := by
    rw [sub_mul,mul_assoc,← hAY,← mul_assoc,hVA,mul_assoc,hVA,hTY,sub_self]
  have hs := mul_support_zero (V*Y-Y*V) A hz
  rw [sub_mul,mul_assoc,← hPY,← mul_assoc,hVP,mul_assoc,hVP,sub_eq_zero] at hs
  exact hs.symm

theorem polar_decomposition (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) (hT : T∈M) :
    ∃ V : H →L[ℂ] H, V∈M ∧ V*CFC.abs T=T ∧
      star V*V=leftSupport (star T) ∧ V*star V=leftSupport T := by
  obtain ⟨V,hVA,hVV,hSS,hVP⟩ := range_partial_isometry (CFC.abs T) T (fun u => (abs_apply_norm T u).symm)
  exact ⟨V,factorization_mem M _ _ _ (abs_mem M T hT) hT hVA hVP,hVA,
    hVV.trans (abs_support T),hSS⟩

end SynchronousBinary.OperatorSupport
