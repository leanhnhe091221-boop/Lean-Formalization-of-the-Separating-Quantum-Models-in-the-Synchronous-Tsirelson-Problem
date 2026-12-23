import SynchronousBinary.Shared.Projections.ProjectionPairColumn

/-! On the range of q, the endpoint of X + N belongs to N, not to X. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem column_endpoint (E F X V q R : A) (hE : IsStarProjection E)
    (hF : IsStarProjection F) (hEF : E*F=0) (hX : 0≤X) (hXE : X≤E)
    (hVi : star V*V=E) (hVf : V*star V=F)
    (hq : q*(E+F)=pairColumn E X V*star (pairColumn E X V))
    (hqR : q*R=R) (hLR : (X+V*X*star V)*R=R) :
    (V*X*star V)*R=R := by
  let J := pairColumn E X V
  let N := V*X*star V
  let S := CFC.sqrt (E-X)
  let C := CFC.sqrt (E+X)
  have hEX := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).2
  have hXE' := (hE.mul_right_and_mul_left_of_nonneg_of_le hX hXE).1
  have hVE : V*E=V := by rw [←hVi]; exact triple_of_initial_projection V (hVi.symm ▸ hE)
  have hFV : F*V=V := by rw [←hVf,mul_assoc,hVi,hVE]
  have hEV : E*V=0 := by rw [←hFV,←mul_assoc,hEF,zero_mul]
  have hFE : F*E=0 := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq,star_zero] using congrArg star hEF
  have hFX : F*X=0 := by rw [←hEX,←mul_assoc,hFE,zero_mul]
  have hEN : E*N=0 := by dsimp [N]; rw [←mul_assoc,←mul_assoc,hEV,zero_mul,zero_mul]
  have hFN : F*N=N := by dsimp [N]; rw [←mul_assoc,←mul_assoc,hFV]
  have hCL : (E+F)*(X+N)=X+N := by rw [mul_add,add_mul,add_mul,hEX,hFX,hEN,hFN,add_zero,zero_add]
  have hCR : (E+F)*R=R := by
    calc
      _=(E+F)*((X+N)*R) := by rw [hLR]
      _=R := by rw [←mul_assoc,hCL,hLR]
  obtain ⟨hJE,_,hJi,_,_,hJw,_⟩ := pair_column_identities E F X V hE hF hEF hX hXE hVi hVf
  change J*E=J at hJE
  change star J*J=E at hJi
  change star J*(X+N)*J=X at hJw
  have hJJ : (J*star J)*R=R := by rw [←hq,mul_assoc,hCR,hqR]
  have hEJs : E*star J=star J := by simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hJE
  have hXJ : X*(star J*R)=star J*R := by
    calc
      _=(star J*(X+N)*J)*(star J*R) := by rw [hJw]
      _=star J*(X+N)*((J*star J)*R) := by noncomm_ring
      _=star J*R := by rw [hJJ,mul_assoc,hLR]
  have hz : (E-X)*(star J*R)=0 := by rw [sub_mul,←mul_assoc E,hEJs,hXJ,sub_self]
  have hSz : S*(star J*R)=0 := sqrt_mul_zero (E-X) (star J*R) hz
  have hES : E*S=S := (column_roots E X hE hX hXE).2.2.1
  have hEJ : E*J=Real.sqrt (1/2) • S := by
    change E*(Real.sqrt (1/2) • (S+V*C))=_
    rw [mul_smul_comm,mul_add,hES,←mul_assoc,hEV,zero_mul,add_zero]
  have hER : E*R=0 := by
    calc
      _=E*((J*star J)*R) := by rw [hJJ]
      _=(E*J)*(star J*R) := by noncomm_ring
      _=0 := by rw [hEJ,smul_mul_assoc,hSz,smul_zero]
  have hXR : X*R=0 := by rw [←hXE',mul_assoc,hER,mul_zero]
  change N*R=R
  simpa only [add_mul,hXR,zero_add] using hLR

end SynchronousBinary.ProjectionDifference
