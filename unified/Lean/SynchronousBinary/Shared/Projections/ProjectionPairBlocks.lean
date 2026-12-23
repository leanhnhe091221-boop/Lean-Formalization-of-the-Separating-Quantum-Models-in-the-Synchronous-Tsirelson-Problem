import SynchronousBinary.Shared.Projections.ProjectionSupportTrace
import SynchronousBinary.Shared.Traces.VonNeumannPolarIntertwining

/-! The actual reducing support and canonical off-diagonal polar blocks of two
projections. The polar part is supported away from the endpoint kernels; no
unproved endpoint equivalence is assumed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1000000 in
theorem pair_polar_blocks (M : VonNeumannAlgebra H) (p q : M.toStarSubalgebra)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    let D := p-q
    let E := support M D⁺
    let F := support M D⁻
    IsStarProjection (E+F) ∧ Commute (E+F) p ∧ Commute (E+F) q ∧ D*(E+F)=D ∧
    ∃ V : M.toStarSubalgebra,
      star V*V=support M (E-D⁺*D⁺) ∧ V*star V=support M (F-D⁻*D⁻) ∧
      V*E=V ∧ F*V=V ∧ V*D⁺=D⁻*V ∧ V*D⁺*star V=D⁻*support M (F-D⁻*D⁻) ∧
      (p+q-1)*(E+F)=CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺) := by
  let D := p-q
  let S := p+q-1
  let R := CFC.abs D
  let E := support M D⁺
  let F := support M D⁻
  have hD : IsSelfAdjoint D := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  have hS : IsSelfAdjoint S := (hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (IsSelfAdjoint.one _)
  have hanti : S*D= -(D*S) := by
    simpa only [neg_mul] using difference_anticommute p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have hRR : R*R=D*D := by simpa only [hD.star_eq] using CFC.abs_mul_abs D
  have hSS : S*S=1-R*R := by rw [hRR]; exact difference_square p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have hDD : Commute (D*D) S := by
    show (D*D)*S=S*(D*D)
    calc
      _= -(D*(S*D)) := by rw [hanti,mul_neg,neg_neg,mul_assoc]
      _= -(D*S)*D := by simp only [mul_assoc,neg_mul]
      _=S*(D*D) := by rw [←hanti,mul_assoc]
  have hRS : Commute R S := by
    change Commute (CFC.sqrt (star D*D)) S
    rw [hD.star_eq]
    exact hDD.cfcₙ_nnreal NNReal.sqrt
  obtain ⟨hSA,hSN⟩ := parts_intertwine D S hD hanti hRS
  have hSE : S*E=F*S := by
    apply Subtype.ext
    exact leftSupport_intertwine (S : H →L[ℂ] H) ((D⁺ : M.toStarSubalgebra) : H →L[ℂ] H) ((D⁻ : M.toStarSubalgebra) : H →L[ℂ] H)
      (hS.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hSA) (congrArg Subtype.val hSN)
  have hSF : S*F=E*S := by
    apply Subtype.ext
    exact leftSupport_intertwine (S : H →L[ℂ] H) ((D⁻ : M.toStarSubalgebra) : H →L[ℂ] H) ((D⁺ : M.toStarSubalgebra) : H →L[ℂ] H)
      (hS.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hSN) (congrArg Subtype.val hSA)
  have hEF : E*F=0 := by
    apply Subtype.ext
    exact leftSupport_orthogonal ((D⁺ : M.toStarSubalgebra) : H →L[ℂ] H) ((D⁻ : M.toStarSubalgebra) : H →L[ℂ] H)
      ((CFC.posPart_nonneg D).isSelfAdjoint.map M.toStarSubalgebra.subtype)
      (congrArg Subtype.val (CFC.posPart_mul_negPart D))
  have hFE : F*E=0 := by
    have hE : IsStarProjection E := support_isProjection M D⁺
    have hF : IsStarProjection F := support_isProjection M D⁻
    simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq,star_zero] using congrArg star hEF
  have hEA : E*D⁺=D⁺ := support_mul M D⁺
  have hFN : F*D⁻=D⁻ := support_mul M D⁻
  have hEN : E*D⁻=0 := by rw [←hFN,←mul_assoc,hEF,zero_mul]
  have hFA : F*D⁺=0 := by rw [←hEA,←mul_assoc,hFE,zero_mul]
  have hE : IsStarProjection E := support_isProjection M D⁺
  have hF : IsStarProjection F := support_isProjection M D⁻
  have hA : IsSelfAdjoint D⁺ := (CFC.posPart_nonneg D).isSelfAdjoint
  have hN : IsSelfAdjoint D⁻ := (CFC.negPart_nonneg D).isSelfAdjoint
  have hAE : D⁺*E=D⁺ := by
    simpa only [star_mul,hA.star_eq,hE.isSelfAdjoint.star_eq] using congrArg star hEA
  have hED : E*D=D⁺ := by
    calc
      _=E*(D⁺-D⁻) := by rw [CFC.posPart_sub_negPart D hD]
      _=D⁺ := by rw [mul_sub,hEA,hEN,sub_zero]
  have hFD : F*D= -D⁻ := by
    calc
      _=F*(D⁺-D⁻) := by rw [CFC.posPart_sub_negPart D hD]
      _= -D⁻ := by rw [mul_sub,hFA,hFN,zero_sub]
  have hDE : D*E=D⁺ := by
    simpa only [star_mul,hD.star_eq,hA.star_eq,hE.isSelfAdjoint.star_eq] using congrArg star hED
  have hDF : D*F= -D⁻ := by
    simpa only [star_mul,star_neg,hD.star_eq,hN.star_eq,hF.isSelfAdjoint.star_eq] using congrArg star hFD
  have hC : IsStarProjection (E+F) := by
    constructor
    · show (E+F)*(E+F)=E+F
      noncomm_ring [hE.isIdempotentElem.eq,hF.isIdempotentElem.eq,hEF,hFE]
    · exact hE.isSelfAdjoint.add hF.isSelfAdjoint
  have hDC : D*(E+F)=D := by
    rw [mul_add,hDE,hDF,←sub_eq_add_neg,CFC.posPart_sub_negPart D hD]
  have hCD : Commute (E+F) D := by
    show (E+F)*D=D*(E+F)
    rw [add_mul,hED,hFD,hDC,←sub_eq_add_neg,CFC.posPart_sub_negPart D hD]
  have hCS : Commute (E+F) S := by
    show (E+F)*S=S*(E+F)
    calc
      _=E*S+F*S := add_mul E F S
      _=S*F+S*E := by rw [←hSF,←hSE]
      _=_ := by noncomm_ring
  have hpformula : (1/2:ℂ) • (1+S+D)=p := by dsimp [S,D]; module
  have hqformula : (1/2:ℂ) • (1+S-D)=q := by dsimp [S,D]; module
  have hCp : Commute (E+F) p := by
    have hc := (((Commute.one_right (E+F)).add_right hCS).add_right hCD).smul_right (1/2:ℂ)
    rwa [hpformula] at hc
  have hCq : Commute (E+F) q := by
    have hc := (((Commute.one_right (E+F)).add_right hCS).sub_right hCD).smul_right (1/2:ℂ)
    rwa [hqformula] at hc
  refine ⟨hC,hCp,hCq,hDC,?_⟩
  let T := S*E
  have hT : T=F*S := hSE
  have hTs : star T=E*S := by
    change star (S*E)=E*S
    rw [star_mul,hE.isSelfAdjoint.star_eq,hS.star_eq]
  have hTs' : star T=S*F := hTs.trans hSF.symm
  have hsq : S*S=1-D*D := difference_square p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have hgram : star T*T=E-D⁺*D⁺ := by
    calc
      _=(E*S)*(S*E) := by rw [hTs]
      _=E*(S*S)*E := by noncomm_ring
      _=E*(1-D*D)*E := by rw [hsq]
      _=E-(E*D)*(D*E) := by noncomm_ring [hE.isIdempotentElem.eq]
      _=_ := by rw [hED,hDE]
  have hfgram : T*star T=F-D⁻*D⁻ := by
    calc
      _=(F*S)*(S*F) := by rw [hTs',hT]
      _=F*(S*S)*F := by noncomm_ring
      _=F*(1-D*D)*F := by rw [hsq]
      _=F-(F*D)*(D*F) := by noncomm_ring [hF.isIdempotentElem.eq]
      _=_ := by rw [hFD,hDF,neg_mul,mul_neg,neg_neg]
  have hTA : T*D⁺=D⁻*T := by
    calc
      _=S*D⁺ := by change (S*E)*D⁺=_; rw [mul_assoc,hEA]
      _=S*(D⁺*E) := by rw [hAE]
      _=(S*D⁺)*E := by rw [mul_assoc]
      _=(D⁻*S)*E := by rw [hSA]
      _=D⁻*T := by rw [mul_assoc]
  obtain ⟨V,hVa,hVi,hVf,hVP,hVA,hVAV⟩ := polar_intertwining M T D⁺ D⁻ hA hN hTA
  have hTE : T*E=T := by change (S*E)*E=S*E; rw [mul_assoc,hE.isIdempotentElem.eq]
  have hFT : F*T=T := by rw [hT,←mul_assoc,hF.isIdempotentElem.eq]
  have hEstar : E*star T=star T := by
    simpa only [star_mul,hE.isSelfAdjoint.star_eq] using congrArg star hTE
  have hiLe : support M (star T)≤E := leftSupport_minimal (star (T : H →L[ℂ] H))
    (E : H →L[ℂ] H) (hE.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hEstar)
  have hfLe : support M T≤F := leftSupport_minimal (T : H →L[ℂ] H)
    (F : H →L[ℂ] H) (hF.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hFT)
  have hIE : support M (star T)*E=support M (star T) :=
    ((support_isProjection M (star T)).le_iff_mul_eq_left hE).mp hiLe
  have hFJ : F*support M T=support M T :=
    ((support_isProjection M T).le_iff_mul_eq_right hF).mp hfLe
  have hVE : V*E=V := by
    calc
      _=(V*support M (star T))*E := by rw [hVP]
      _=V := by rw [mul_assoc,hIE,hVP]
  have hJV : support M T*V=V := by rw [←hVf,mul_assoc,hVi,hVP]
  have hFV : F*V=V := by
    calc
      _=F*(support M T*V) := by rw [hJV]
      _=V := by rw [←mul_assoc,hFJ,hJV]
  have hiSupport : support M (E-D⁺*D⁺)=support M (star T) := by
    rw [←hgram,support_star_mul]
  have hfSupport : support M (F-D⁻*D⁻)=support M T := by
    rw [←hfgram]
    simpa only [star_star] using support_star_mul M (star T)
  have habs : CFC.abs T=CFC.sqrt (E-D⁺*D⁺) := by
    change CFC.sqrt (star T*T)=_
    rw [hgram]
  refine ⟨V,hVi.trans hiSupport.symm,hVf.trans hfSupport.symm,hVE,hFV,hVA,?_,?_⟩
  · rw [hfSupport]
    exact hVAV
  · change S*(E+F)=_
    calc
      _=T+star T := by rw [mul_add,hSF,←hTs]
      _=V*CFC.abs T+star (V*CFC.abs T) := by rw [hVa]
      _=_ := by rw [star_mul,(CFC.abs_nonneg T).isSelfAdjoint.star_eq,habs,add_comm]

end SynchronousBinary.ProjectionDifference
