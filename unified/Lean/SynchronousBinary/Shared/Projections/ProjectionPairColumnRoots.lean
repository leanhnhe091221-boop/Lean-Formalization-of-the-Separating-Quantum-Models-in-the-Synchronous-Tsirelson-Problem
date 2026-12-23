import SynchronousBinary.Shared.Projections.ProjectionPairCompletion

/-! Square-root coefficients for the column of the two-projection decomposition. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma sqrt_supported (E X : A) (hE : IsStarProjection E) (hX : IsSelfAdjoint X)
    (hEX : E*X=X) :
    E*CFC.sqrt X=CFC.sqrt X ∧ CFC.sqrt X*E=CFC.sqrt X := by
  have hXE : X*E=X := by
    simpa only [star_mul,hE.isSelfAdjoint.star_eq,hX.star_eq] using congrArg star hEX
  have hz : X*(1-E)=0 := by rw [mul_sub,mul_one,hXE,sub_self]
  have hr := sqrt_mul_zero X (1-E) hz
  rw [mul_sub,mul_one,sub_eq_zero] at hr
  refine ⟨?_,hr.symm⟩
  simpa only [star_mul,hE.isSelfAdjoint.star_eq,(CFC.sqrt_nonneg X).isSelfAdjoint.star_eq]
    using congrArg star hr.symm

theorem column_roots (E X : A) (hE : IsStarProjection E) (hX : 0≤X) (hXE : X≤E) :
    let S := CFC.sqrt (E-X)
    let C := CFC.sqrt (E+X)
    S*S=E-X ∧ C*C=E+X ∧ E*S=S ∧ S*E=S ∧ E*C=C ∧ C*E=C ∧
    Commute S X ∧ Commute C X ∧ Commute S C ∧
    S*C=CFC.sqrt (E-X*X) := by
  have hEX := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).2
  have hXE' := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).1
  have hEc : Commute E X := hEX.trans hXE'.symm
  have hm : 0≤E-X := sub_nonneg.mpr hXE
  have hp : 0≤E+X := add_nonneg hE.nonneg hX
  have hEm : E*(E-X)=E-X := by rw [mul_sub,hE.isIdempotentElem.eq,hEX]
  have hEp : E*(E+X)=E+X := by rw [mul_add,hE.isIdempotentElem.eq,hEX]
  have hS := sqrt_supported E (E-X) hE hm.isSelfAdjoint hEm
  have hC := sqrt_supported E (E+X) hE hp.isSelfAdjoint hEp
  have hSX : Commute (CFC.sqrt (E-X)) X :=
    (hEc.sub_left (Commute.refl X)).cfcₙ_nnreal NNReal.sqrt
  have hCX : Commute (CFC.sqrt (E+X)) X :=
    (hEc.add_left (Commute.refl X)).cfcₙ_nnreal NNReal.sqrt
  have hmp : Commute (E-X) (E+X) := by
    show (E-X)*(E+X)=(E+X)*(E-X)
    noncomm_ring [hEX,hXE']
  have hSC : Commute (CFC.sqrt (E-X)) (CFC.sqrt (E+X)) :=
    ((hmp.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt).symm
  refine ⟨CFC.sqrt_mul_sqrt_self _ hm,CFC.sqrt_mul_sqrt_self _ hp,
    hS.1,hS.2,hC.1,hC.2,hSX,hCX,hSC,?_⟩
  apply (CFC.sqrt_unique ?_ (hSC.mul_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _))).symm
  calc
    _=(CFC.sqrt (E-X)*CFC.sqrt (E-X))*(CFC.sqrt (E+X)*CFC.sqrt (E+X)) := by
      rw [mul_assoc,←mul_assoc (CFC.sqrt (E+X)),hSC.symm.eq]
      noncomm_ring
    _=(E-X)*(E+X) := by rw [CFC.sqrt_mul_sqrt_self _ hm,CFC.sqrt_mul_sqrt_self _ hp]
    _=E-X*X := by noncomm_ring [hE.isIdempotentElem.eq,hEX,hXE']

theorem sqrt_compression (E X : A) (hE : IsStarProjection E) (hX : 0≤X) (hXE : X≤E) :
    CFC.sqrt (1-X)*E=CFC.sqrt (E-X) := by
  have hEX := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).2
  have hXE' := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).1
  have hc : Commute (1-X) E := (Commute.one_left E).sub_left (hXE'.trans hEX.symm)
  have hr : Commute (CFC.sqrt (1-X)) E := hc.cfcₙ_nnreal NNReal.sqrt
  have hpos : 0≤1-X := sub_nonneg.mpr (hXE.trans hE.le_one)
  apply (CFC.sqrt_unique ?_ (hr.mul_nonneg (CFC.sqrt_nonneg _) hE.nonneg)).symm
  calc
    _=(CFC.sqrt (1-X)*CFC.sqrt (1-X))*(E*E) := by
      rw [mul_assoc,←mul_assoc E,hr.symm.eq]
      noncomm_ring
    _=(1-X)*E := by rw [CFC.sqrt_mul_sqrt_self _ hpos,hE.isIdempotentElem.eq]
    _=E-X := by rw [sub_mul,one_mul,hXE']

end SynchronousBinary.ProjectionDifference
