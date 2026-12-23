import SynchronousBinary.Shared.Traces.FactorProjectionEquivalence
import SynchronousBinary.Shared.Projections.ProjectionPairEndpoints

/-! The complete equal-trace two-projection lemma. The canonical polar part is
extended by a constructed factor equivalence between its endpoint defects. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor OperatorSupport

section Algebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma triple_of_initial_projection (v : A) (hi : IsStarProjection (star v*v)) :
    v*(star v*v)=v := by
  let I := star v*v
  have hI : IsStarProjection I := hi
  have hz : v*(1-I)=0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    calc
      _=(1-I)*(star v*v)*(1-I) := by
        rw [star_mul,hI.one_sub.isSelfAdjoint.star_eq]
        noncomm_ring
      _=(1-I)*I*(1-I) := rfl
      _=0 := by rw [hI.one_sub_mul_self,zero_mul]
  rw [mul_sub,mul_one,sub_eq_zero] at hz
  exact hz.symm

lemma sqrt_mul_zero (G K : A) (hGK : G*K=0) : CFC.sqrt G*K=0 := by
  by_cases hG : 0≤G
  · apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    calc
      _=star K*(CFC.sqrt G*CFC.sqrt G)*K := by
        rw [star_mul,(CFC.sqrt_nonneg G).isSelfAdjoint.star_eq]
        noncomm_ring
      _=0 := by rw [CFC.sqrt_mul_sqrt_self G hG,mul_assoc,hGK,mul_zero]
  · rw [CFC.sqrt_of_not_nonneg hG,zero_mul]

end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem equal_trace_pair_decomposition (M : VonNeumannAlgebra H) (hfactor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : τ p=τ q) :
    let D := p-q
    let E := support M D⁺
    let F := support M D⁻
    τ (D⁻*D⁻)=(1/2:ℂ)*τ (D*D) ∧ E*F=0 ∧
    IsStarProjection (E+F) ∧ Commute (E+F) p ∧ Commute (E+F) q ∧
    D*(E+F)=D ∧ D*E=D⁺ ∧ D*F= -D⁻ ∧
    ∃ V : M.toStarSubalgebra, star V*V=E ∧ V*star V=F ∧ V*D⁺*star V=D⁻ ∧
      (p+q-1)*(E+F)=CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺) := by
  let D := p-q
  let E := support M D⁺
  let F := support M D⁻
  let I := support M (E-D⁺*D⁺)
  let J := support M (F-D⁻*D⁻)
  let K := E-I
  let R := F-J
  have hD : IsSelfAdjoint D := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  have hA : IsSelfAdjoint D⁺ := (CFC.posPart_nonneg D).isSelfAdjoint
  have hN : IsSelfAdjoint D⁻ := (CFC.negPart_nonneg D).isSelfAdjoint
  have hE : IsStarProjection E := support_isProjection M D⁺
  have hF : IsStarProjection F := support_isProjection M D⁻
  have hI : IsStarProjection I := support_isProjection M _
  have hJ : IsStarProjection J := support_isProjection M _
  have hEA : E*D⁺=D⁺ := support_mul M D⁺
  have hFN : F*D⁻=D⁻ := support_mul M D⁻
  have hNF : D⁻*F=D⁻ := by simpa only [star_mul,hN.star_eq,hF.isSelfAdjoint.star_eq] using congrArg star hFN
  have hEF : E*F=0 := by
    apply Subtype.ext
    exact leftSupport_orthogonal ((D⁺ : M.toStarSubalgebra) : H →L[ℂ] H)
      ((D⁻ : M.toStarSubalgebra) : H →L[ℂ] H) (hA.map M.toStarSubalgebra.subtype)
      (congrArg Subtype.val (CFC.posPart_mul_negPart D))
  have hFE : F*E=0 := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,hF.isSelfAdjoint.star_eq,star_zero] using congrArg star hEF
  have hEN : E*D⁻=0 := by rw [←hFN,←mul_assoc,hEF,zero_mul]
  have hFA : F*D⁺=0 := by rw [←hEA,←mul_assoc,hFE,zero_mul]
  have hED : E*D=D⁺ := by
    calc
      _=E*(D⁺-D⁻) := by rw [CFC.posPart_sub_negPart D hD]
      _=D⁺ := by rw [mul_sub,hEA,hEN,sub_zero]
  have hFD : F*D= -D⁻ := by
    calc
      _=F*(D⁺-D⁻) := by rw [CFC.posPart_sub_negPart D hD]
      _= -D⁻ := by rw [mul_sub,hFA,hFN,zero_sub]
  have hDE : D*E=D⁺ := by simpa only [star_mul,hD.star_eq,hA.star_eq,hE.isSelfAdjoint.star_eq] using congrArg star hED
  have hDF : D*F= -D⁻ := by simpa only [star_mul,star_neg,hD.star_eq,hN.star_eq,hF.isSelfAdjoint.star_eq] using congrArg star hFD
  obtain ⟨hC,hCp,hCq,hDC,V,hVi,hVf,hVE,hFV,hVA,_,hblock⟩ := pair_polar_blocks M p q hp hq
  change star V*V=I at hVi
  change V*star V=J at hVf
  change V*E=V at hVE
  change F*V=V at hFV
  change V*D⁺=D⁻*V at hVA
  change (p+q-1)*(E+F)=CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺) at hblock
  refine ⟨(square_trace_balance τ htr p q hp hq hpq).2,hEF,hC,hCp,hCq,hDC,hDE,hDF,?_⟩
  have hKdef : K=1-support M (1-D⁺) := endpoint_defect M D⁺ E (CFC.posPart_nonneg D) hE hEA
  have hRdef : R=1-support M (1-D⁻) := endpoint_defect M D⁻ F (CFC.negPart_nonneg D) hF hFN
  obtain ⟨hKp,hKchar⟩ := eigen_one_projection M D⁺ hA
  obtain ⟨hRp,hRchar⟩ := eigen_one_projection M D⁻ hN
  have hK : IsStarProjection K := hKdef.symm ▸ hKp
  have hR : IsStarProjection R := hRdef.symm ▸ hRp
  have hAK : D⁺*K=K := (hKchar K).mpr (by rw [←hKdef]; exact hK.isIdempotentElem.eq)
  have hNR : D⁻*R=R := (hRchar R).mpr (by rw [←hRdef]; exact hR.isIdempotentElem.eq)
  have hKA : K*D⁺=K := by simpa only [star_mul,hA.star_eq,hK.isSelfAdjoint.star_eq] using congrArg star hAK
  have ht : τ R=τ K := by rw [hKdef,hRdef]; exact (pair_endpoint_traces M τ htr p q hp hq hpq).symm
  obtain ⟨U,hUi,hUf,hUtr⟩ := equal_trace_projection_equivalence M hfactor τ htr hfaith R K hR hK ht
  let v : PartialIsometry M := ⟨V,triple_of_initial_projection V (by rw [hVi]; exact hI)⟩
  let u : PartialIsometry M := ⟨U,hUtr⟩
  have hvI : v.initial=I := hVi
  have hvJ : v.final=J := hVf
  have huK : u.initial=K := hUi
  have huR : u.final=R := hUf
  have hIE : I*E=I := by rw [←hVi,mul_assoc,hVE]
  have hEI : E*I=I := by simpa only [star_mul,hE.isSelfAdjoint.star_eq,hI.isSelfAdjoint.star_eq] using congrArg star hIE
  have hFJ : F*J=J := by rw [←hVf,←mul_assoc,hFV]
  have hJF : J*F=J := by simpa only [star_mul,hF.isSelfAdjoint.star_eq,hJ.isSelfAdjoint.star_eq] using congrArg star hFJ
  have hi : v.initial*u.initial=0 := by rw [hvI,huK]; change I*(E-I)=0; rw [mul_sub,hIE,hI.isIdempotentElem.eq,sub_self]
  have hf : v.final*u.final=0 := by rw [hvJ,huR]; change J*(F-J)=0; rw [mul_sub,hJF,hJ.isIdempotentElem.eq,sub_self]
  obtain ⟨W,hW,hWi,hWf,_⟩ := PartialIsometry.orthogonal_add v u hi hf
  have hWiE : W.initial=E := by rw [hWi,hvI,huK]; change I+(E-I)=E; abel
  have hWfF : W.final=F := by rw [hWf,hvJ,huR]; change J+(F-J)=F; abel
  have hUK : U*K=U := by rw [←hUi]; exact hUtr
  have hRU : R*U=U := by rw [←hUf,mul_assoc,hUtr]
  have hUA : U*D⁺=U := by rw [←hUK, mul_assoc,hKA,hUK]
  have hNU : D⁻*U=U := by rw [←hRU,←mul_assoc,hNR,hRU]
  have hWA : W.val*D⁺=D⁻*W.val := by
    change W.val=V+U at hW
    rw [hW,add_mul,mul_add,hVA,hUA,hNU]
  have hconj : W.val*D⁺*star W.val=D⁻ := by
    rw [hWA,mul_assoc]
    change D⁻*W.final=D⁻
    rw [hWfF,hNF]
  have hEK : E*K=K := by change E*(E-I)=E-I; rw [mul_sub,hE.isIdempotentElem.eq,hEI]
  have hGK : (E-D⁺*D⁺)*K=0 := by rw [sub_mul,hEK,mul_assoc,hAK,hAK,sub_self]
  have hrootK := sqrt_mul_zero (E-D⁺*D⁺) K hGK
  have hKroot : K*CFC.sqrt (E-D⁺*D⁺)=0 := by
    simpa only [star_mul,hK.isSelfAdjoint.star_eq,(CFC.sqrt_nonneg (E-D⁺*D⁺)).isSelfAdjoint.star_eq,star_zero]
      using congrArg star hrootK
  have hUr : U*CFC.sqrt (E-D⁺*D⁺)=0 := by rw [←hUK,mul_assoc,hKroot,mul_zero]
  have hrU : CFC.sqrt (E-D⁺*D⁺)*star U=0 := by
    simpa only [star_mul,(CFC.sqrt_nonneg (E-D⁺*D⁺)).isSelfAdjoint.star_eq,star_zero] using congrArg star hUr
  refine ⟨W.val,hWiE,hWfF,hconj,?_⟩
  change W.val=V+U at hW
  change (p+q-1)*(E+F)=CFC.sqrt (E-D⁺*D⁺)*star W.val+W.val*CFC.sqrt (E-D⁺*D⁺)
  calc
    _=CFC.sqrt (E-D⁺*D⁺)*star V+V*CFC.sqrt (E-D⁺*D⁺) := hblock
    _=_ := by rw [hW,star_add,mul_add,add_mul,hrU,hUr,add_zero,add_zero]

end SynchronousBinary.ProjectionDifference
