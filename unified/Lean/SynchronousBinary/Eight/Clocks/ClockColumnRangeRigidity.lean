import SynchronousBinary.Shared.Projections.ProjectionPairColumnEndpoint
import SynchronousBinary.Shared.Projections.ProjectionRangeComparison
import SynchronousBinary.Shared.Projections.ProjectionTraceSaturation

/-! The range comparison and measured trace equalities force the clock column's
commuting corner and its residual endpoint projection. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem column_range_rigidity (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (E F X V q B Z : A) (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : E*F=0) (hX : 0≤X) (hXE : X≤E)
    (hVi : star V*V=E) (hVf : V*star V=F)
    (hq : IsStarProjection q) (hB : IsStarProjection B) (hZ : IsStarProjection Z)
    (hBE : B≤E) (hZq : Z≤q) (hZB : (q-Z)*B=0)
    (hqC : q*(E+F)=pairColumn E X V*star (pairColumn E X V))
    (hL : X+V*X*star V≤1) (hu : IsUnit (B*(1-X)*B+(1-B)))
    (d : ℂ) (htZ : τ Z=τ B+d) (hwZ : τ (Z*(X+V*X*star V))=τ (B*X)+d) :
    Commute B X ∧ ∃ R : A, IsStarProjection R ∧
      Z=pairColumn E X V*B*star (pairColumn E X V)+R ∧
      (pairColumn E X V*B*star (pairColumn E X V))*R=0 ∧
      τ R=d ∧ (V*X*star V)*R=R := by
  let J := pairColumn E X V
  let N := V*X*star V
  let T := CFC.sqrt (1-X)*B
  have hEB : E*B=B := (hB.le_iff_mul_eq_right hE).mp hBE
  have hBE' : B*E=B := (hB.le_iff_mul_eq_left hE).mp hBE
  have hD : 0≤1-X := sub_nonneg.mpr (hXE.trans hE.le_one)
  have hT : T=CFC.sqrt (E-X)*B := by
    calc
      _=CFC.sqrt (1-X)*(E*B) := by rw [hEB]
      _=CFC.sqrt (E-X)*B := by rw [←mul_assoc,sqrt_compression E X hE hX hXE]
  have hES := (column_roots E X hE hX hXE).2.2.1
  have hET : E*T=T := by rw [hT,←mul_assoc,hES]
  obtain ⟨a,ha,haT,⟨C,hTC⟩,hta,hle,he,hcomm⟩ :=
    ProjectionCorner.range_comparison τ htr hf B (1-X) hB hD hu
  simp only [sub_sub_cancel] at hle he
  have hEa : E*a=a := by rw [←hTC,←mul_assoc,hET]
  have haE : a*E=a := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,ha.isSelfAdjoint.star_eq] using congrArg star hEa
  obtain ⟨hJE,_,hJi,_,_,hJw,hJrange⟩ := pair_column_identities E F X V hE hF hEF hX hXE hVi hVf
  change J*E=J at hJE
  change star J*J=E at hJi
  change star J*(X+N)*J=X at hJw
  have hFE : F*E=0 := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq,star_zero] using congrArg star hEF
  have hCE : (E+F)*E=E := by rw [add_mul,hE.isIdempotentElem.eq,hFE,add_zero]
  have hqE : q*E=Real.sqrt (1/2) • (J*CFC.sqrt (E-X)) := by
    calc
      _=q*(E+F)*E := by rw [mul_assoc,hCE]
      _=_ := by rw [hqC]; exact hJrange
  have hqB : q*B=Real.sqrt (1/2) • (J*T) := by
    calc
      _=q*E*B := by rw [mul_assoc,hEB]
      _=_ := by rw [hqE,smul_mul_assoc,mul_assoc,←hT]
  have hZq' : Z*q=Z := (hZ.le_iff_mul_eq_left hq).mp hZq
  have hZqB : Z*(q*B)=q*B := by
    rw [←mul_assoc,hZq']
    rw [sub_mul,sub_eq_zero] at hZB
    exact hZB.symm
  have hZJT : Z*(J*T)=J*T := by
    apply smul_right_injective A (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<1/2)))
    simpa only [hqB,mul_smul_comm] using hZqB
  have hZJa : Z*(J*a)=J*a := by
    calc
      _=Z*(J*(T*C)) := by rw [hTC]
      _=(Z*(J*T))*C := by noncomm_ring
      _=J*a := by rw [hZJT,mul_assoc,hTC]
  let P := J*a*star J
  have hP : IsStarProjection P := by
    constructor
    · change (J*a*star J)*(J*a*star J)=J*a*star J
      calc
        _=J*(a*(star J*J)*a)*star J := by noncomm_ring
        _=_ := by rw [hJi,haE,ha.isIdempotentElem.eq]
    · change star (J*a*star J)=J*a*star J
      simp only [star_mul,star_star,ha.isSelfAdjoint.star_eq,mul_assoc]
  have hZP : Z*P=P := by dsimp [P]; rw [←mul_assoc,hZJa]
  have hPZ : P≤Z := (hP.le_iff_mul_eq_right hZ).mpr hZP
  have htP : τ P=τ a := by
    dsimp [P]
    rw [htr,←mul_assoc,hJi,hEa]
  have hwP : τ (P*(X+N))=τ (a*X) := by
    calc
      _=τ ((J*a)*(star J*(X+N))) := by dsimp [P]; rw [mul_assoc]
      _=τ ((star J*(X+N))*(J*a)) := htr _ _
      _=τ ((star J*(X+N)*J)*a) := by simp only [mul_assoc]
      _=τ (a*X) := by rw [hJw,htr]
  obtain ⟨heq,R,hR,hZR,hPR,htR,hLR⟩ := trace_range_saturation τ htr hf P Z (X+N)
    hP hZ hPZ hL (τ (B*X)) d (by rw [htP,hta]; exact htZ) hwZ (hwP ▸ hle)
  have hc : Commute B (1-X) := he.mp (hwP.symm.trans heq)
  have haB : a=B := hcomm hc
  have hcX : Commute B X := by
    simpa only [sub_sub_cancel] using (Commute.one_right B).sub_right hc
  have hqP : q*P=P := by
    have hPq := hPZ.trans hZq
    exact (hP.le_iff_mul_eq_right hq).mp hPq
  have hqR : q*R=R := by
    have hzq := (hZ.le_iff_mul_eq_right hq).mp hZq
    rw [hZR,mul_add,hqP] at hzq
    exact add_left_cancel hzq
  have hNR : N*R=R := column_endpoint E F X V q R hE hF hEF hX hXE hVi hVf hqC hqR hLR
  refine ⟨hcX,R,hR,?_,?_,htR,hNR⟩
  · simpa only [P,haB] using hZR
  · simpa only [P,haB] using hPR

end SynchronousBinary.ProjectionDifference
