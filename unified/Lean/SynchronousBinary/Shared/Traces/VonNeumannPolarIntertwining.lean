import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder
import SynchronousBinary.Shared.Traces.OperatorSupportOrder
import Mathlib.Tactic.NoncommRing

/-! Polar decomposition inside the original algebra preserves self-adjoint
intertwining relations, including when the operator range is not closed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannOrder
open scoped ComplexOrder
open OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma coe_sqrt (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) (ha : 0≤a) :
    ((CFC.sqrt a : M.toStarSubalgebra) : H →L[ℂ] H)=CFC.sqrt (a : H →L[ℂ] H) := by
  exact (CFC.sqrt_unique (congrArg Subtype.val (CFC.sqrt_mul_sqrt_self a ha))
    (show 0≤((CFC.sqrt a : M.toStarSubalgebra) : H →L[ℂ] H) from CFC.sqrt_nonneg a)).symm

lemma coe_abs (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) :
    ((CFC.abs a : M.toStarSubalgebra) : H →L[ℂ] H)=CFC.abs (a : H →L[ℂ] H) :=
  coe_sqrt M (star a*a) (star_mul_self_nonneg a)

lemma support_abs (M : VonNeumannAlgebra H) (a : M.toStarSubalgebra) :
    support M (CFC.abs a)=support M (star a) := by
  apply Subtype.ext
  change leftSupport ((CFC.abs a : M.toStarSubalgebra) : H →L[ℂ] H)=leftSupport (star (a : H →L[ℂ] H))
  rw [coe_abs,abs_support]

lemma support_commute (M : VonNeumannAlgebra H) (a b : M.toStarSubalgebra)
    (ha : IsSelfAdjoint a) (hc : Commute a b) : Commute a (support M b) := by
  apply Subtype.ext
  exact leftSupport_intertwine (a : H →L[ℂ] H) (b : H →L[ℂ] H) (b : H →L[ℂ] H)
    (ha.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hc.eq) (congrArg Subtype.val hc.eq)

theorem polar_supported (M : VonNeumannAlgebra H) (T : M.toStarSubalgebra) :
    ∃ V : M.toStarSubalgebra, V*CFC.abs T=T ∧
      star V*V=support M (star T) ∧ V*star V=support M T ∧
      V*support M (star T)=V := by
  obtain ⟨V,hVA,hVi,hVf,hVP⟩ := range_partial_isometry (CFC.abs (T : H →L[ℂ] H))
    (T : H →L[ℂ] H) (fun u => (abs_apply_norm (T : H →L[ℂ] H) u).symm)
  have hVm := factorization_mem M _ _ V (abs_mem M _ T.property) T.property hVA hVP
  refine ⟨⟨V,hVm⟩,?_,?_,?_,?_⟩
  · apply Subtype.ext
    change V*((CFC.abs T : M.toStarSubalgebra) : H →L[ℂ] H)=(T : H →L[ℂ] H)
    rwa [coe_abs]
  · apply Subtype.ext
    exact hVi.trans (abs_support (T : H →L[ℂ] H))
  · exact Subtype.ext hVf
  · apply Subtype.ext
    change V*leftSupport (star (T : H →L[ℂ] H))=V
    simpa only [abs_support] using hVP

theorem polar_intertwining (M : VonNeumannAlgebra H) (T A B : M.toStarSubalgebra)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hTA : T*A=B*T) :
    ∃ V : M.toStarSubalgebra, V*CFC.abs T=T ∧
      star V*V=support M (star T) ∧ V*star V=support M T ∧
      V*support M (star T)=V ∧ V*A=B*V ∧ V*A*star V=B*support M T := by
  obtain ⟨V,hVabs,hVi,hVf,hVP⟩ := polar_supported M T
  have hat : A*star T=star T*B := by
    simpa only [star_mul,hA.star_eq,hB.star_eq] using congrArg star hTA
  have hc : Commute A (star T*T) := by
    show A*(star T*T)=(star T*T)*A
    rw [←mul_assoc,hat,mul_assoc,←hTA,mul_assoc]
  have hca : Commute A (CFC.abs T) := (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hci : Commute A (support M (star T)) := by
    rw [←support_abs]
    exact support_commute M A (CFC.abs T) hA hca
  have hz : (B*V-V*A)*CFC.abs T=0 := by
    calc
      _=B*(V*CFC.abs T)-V*(A*CFC.abs T) := by noncomm_ring
      _=B*T-V*(CFC.abs T*A) := by rw [hVabs,hca.eq]
      _=B*T-T*A := by rw [←mul_assoc,hVabs]
      _=0 := by rw [hTA,sub_self]
  have hs : (B*V-V*A)*support M (CFC.abs T)=0 := by
    apply Subtype.ext
    exact mul_support_zero ((B*V-V*A : M.toStarSubalgebra) : H →L[ℂ] H)
      ((CFC.abs T : M.toStarSubalgebra) : H →L[ℂ] H) (congrArg Subtype.val hz)
  rw [support_abs] at hs
  have he : (B*V-V*A)*support M (star T)=B*V-V*A := by
    calc
      _=B*(V*support M (star T))-V*(A*support M (star T)) := by noncomm_ring
      _=B*V-V*(support M (star T)*A) := by rw [hVP,hci.eq]
      _=B*V-(V*support M (star T))*A := by rw [mul_assoc]
      _=B*V-V*A := by rw [hVP]
  rw [he,sub_eq_zero] at hs
  refine ⟨V,hVabs,hVi,hVf,hVP,hs.symm,?_⟩
  rw [hs.symm,mul_assoc,hVf]

lemma support_star_mul (M : VonNeumannAlgebra H) (T : M.toStarSubalgebra) :
    support M (star T*T)=support M (star T) := by
  apply Subtype.ext
  change leftSupport (star (T : H →L[ℂ] H)*(T : H →L[ℂ] H))=
    leftSupport (star (T : H →L[ℂ] H))
  have hk : (star (T : H →L[ℂ] H)*(T : H →L[ℂ] H)).ker=(T : H →L[ℂ] H).ker :=
    (T : H →L[ℂ] H).ker_adjoint_comp_self
  have hs : (star (T : H →L[ℂ] H)*(T : H →L[ℂ] H)).adjoint=
      star (T : H →L[ℂ] H)*(T : H →L[ℂ] H) := (star_mul_self_nonneg (T : H →L[ℂ] H)).isSelfAdjoint.star_eq
  have he : (star (T : H →L[ℂ] H)*(T : H →L[ℂ] H)).range.topologicalClosure=
      (star (T : H →L[ℂ] H)).range.topologicalClosure := by
    rw [←hs,←ContinuousLinearMap.orthogonal_ker,hk]
    exact (T : H →L[ℂ] H).orthogonal_ker
  unfold leftSupport
  congr 1

end SynchronousBinary.VonNeumannOrder
