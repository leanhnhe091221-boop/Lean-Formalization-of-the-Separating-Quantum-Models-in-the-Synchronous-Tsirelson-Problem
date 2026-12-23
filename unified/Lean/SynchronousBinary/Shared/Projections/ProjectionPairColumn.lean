import SynchronousBinary.Shared.Projections.ProjectionPairColumnRoots
import SynchronousBinary.Shared.Projections.ProjectionPairColumnDefinitions

/-! The column associated to the full partial isometry of a projection pair. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem pair_column_identities (E F X V : A) (hE : IsStarProjection E)
    (hF : IsStarProjection F) (hEF : E*F=0) (hX : 0≤X) (hXE : X≤E)
    (hVi : star V*V=E) (hVf : V*star V=F) :
    let J := pairColumn E X V
    let N := V*X*star V
    J*E=J ∧ (E+F)*J=J ∧ star J*J=E ∧ IsStarProjection (J*star J) ∧
    J*star J=(1/2:ℝ) • (E+F+CFC.sqrt (E-X*X)*star V+V*CFC.sqrt (E-X*X)-X+N) ∧
    star J*(X+N)*J=X ∧
    J*star J*E=Real.sqrt (1/2) • (J*CFC.sqrt (E-X)) := by
  let S := CFC.sqrt (E-X)
  let C := CFC.sqrt (E+X)
  let T := S+V*C
  let k : ℝ := Real.sqrt (1/2)
  let J := pairColumn E X V
  let N := V*X*star V
  have hkk : k*k=(1/2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hJ : J=k • T := rfl
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hC : IsSelfAdjoint C := (CFC.sqrt_nonneg _).isSelfAdjoint
  obtain ⟨hSS,hCC,hES,hSE,hEC,hCE,hSX,hCX,hSC,hroot⟩ := column_roots E X hE hX hXE
  change S*S=E-X at hSS
  change C*C=E+X at hCC
  change E*S=S at hES
  change S*E=S at hSE
  change E*C=C at hEC
  change C*E=C at hCE
  change Commute S X at hSX
  change Commute C X at hCX
  change Commute S C at hSC
  change S*C=CFC.sqrt (E-X*X) at hroot
  have hEX := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).2
  have hXE' := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).1
  have hVE : V*E=V := by rw [←hVi]; exact triple_of_initial_projection V (hVi.symm ▸ hE)
  have hFV : F*V=V := by rw [←hVf,mul_assoc,hVi,hVE]
  have hEV : E*V=0 := by rw [←hFV,←mul_assoc,hEF,zero_mul]
  have hVsE : star V*E=0 := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,star_zero] using congrArg star hEV
  have hEVs : E*star V=star V := by simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hVE
  have hFE : F*E=0 := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq,star_zero] using congrArg star hEF
  have hSV : S*V=0 := by rw [←hSE,mul_assoc,hEV,mul_zero]
  have hVsS : star V*S=0 := by rw [←hES,←mul_assoc,hVsE,zero_mul]
  have hFS : F*S=0 := by rw [←hES,←mul_assoc,hFE,zero_mul]
  have hXV : X*V=0 := by rw [←hXE',mul_assoc,hEV,mul_zero]
  have hTs : star T=S+C*star V := by dsimp [T]; rw [star_add,star_mul,hS.star_eq,hC.star_eq]
  have hTE : T*E=T := by dsimp [T]; rw [add_mul,hSE,mul_assoc,hCE]
  have hCT : (E+F)*T=T := by
    dsimp [T]
    rw [mul_add,add_mul,hES,hFS,add_zero,←mul_assoc,add_mul,hEV,hFV,zero_add]
  have hgram : star T*T=(2:ℝ) • E := by
    calc
      _=S*S+S*V*C+C*(star V*S)+C*(star V*V)*C := by rw [hTs]; dsimp [T]; noncomm_ring
      _=(E-X)+(E+X) := by rw [hSV,zero_mul,hVsS,mul_zero,hVi,hCE,hSS,hCC]; abel
      _=(2:ℝ) • E := by module
  have hfinal : T*star T=E+F+CFC.sqrt (E-X*X)*star V+V*CFC.sqrt (E-X*X)-X+N := by
    calc
      _=S*S+(S*C)*star V+V*(C*S)+V*(C*C)*star V := by rw [hTs]; dsimp [T]; noncomm_ring
      _=(E-X)+CFC.sqrt (E-X*X)*star V+V*CFC.sqrt (E-X*X)+V*(E+X)*star V := by rw [hSS,hCC,hSC.symm.eq,hroot]
      _=_ := by dsimp [N]; rw [mul_add,add_mul,hVE,hVf]; abel
  have hNV : N*V=V*X := by dsimp [N]; rw [mul_assoc,mul_assoc,hVi,hXE']
  have hNS : N*S=0 := by dsimp [N]; rw [mul_assoc,hVsS,mul_zero]
  have hweight : (X+N)*T=T*X := by
    dsimp [T]
    rw [mul_add,add_mul,add_mul,hNS,add_zero,←mul_assoc X,hXV,zero_mul,zero_add,←mul_assoc N,hNV,hSX.symm.eq]
    rw [add_mul]
    congr 1
    calc
      V*X*C=V*(X*C) := mul_assoc _ _ _
      _=V*(C*X) := by rw [hCX.symm.eq]
      _=V*C*X := (mul_assoc _ _ _).symm
  have hJE : J*E=J := by rw [hJ,smul_mul_assoc,hTE]
  have hCJ : (E+F)*J=J := by rw [hJ,mul_smul_comm,hCT]
  have hJi : star J*J=E := by
    rw [hJ,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,hkk,hgram,smul_smul]
    norm_num
  have hJp : IsStarProjection (J*star J) := by
    constructor
    · show (J*star J)*(J*star J)=J*star J
      calc
        _=J*(star J*J)*star J := by noncomm_ring
        _=J*star J := by rw [hJi,hJE]
    · simp only [IsSelfAdjoint,star_mul,star_star]
  refine ⟨hJE,hCJ,hJi,hJp,?_,?_,?_⟩
  · change J*star J=_
    rw [hJ,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,hkk,hfinal]
  · change star J*(X+N)*J=X
    have hw : (X+N)*J=J*X := by rw [hJ,mul_smul_comm,hweight,smul_mul_assoc]
    rw [mul_assoc,hw,←mul_assoc,hJi,hEX]
  · change J*star J*E=k • (J*S)
    have hsE : star T*E=S := by rw [hTs,add_mul,hSE,mul_assoc,hVsE,mul_zero,add_zero]
    have hsJE : star J*E=k • S := by
      rw [hJ,star_smul,star_trivial,smul_mul_assoc,hsE]
    rw [mul_assoc,hsJE,mul_smul_comm]

end SynchronousBinary.ProjectionDifference
