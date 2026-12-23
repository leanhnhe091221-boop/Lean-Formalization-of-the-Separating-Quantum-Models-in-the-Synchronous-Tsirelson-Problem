import SynchronousBinary.Shared.Projections.ProjectionPairBlocks

/-! The defects of the canonical polar blocks are precisely the projections at
the eigenvalue one. Their traces agree for an equal-trace projection pair. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.VonNeumannOrder
open scoped ComplexOrder CStarAlgebra
open OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma support_mul_zero (M : VonNeumannAlgebra H) (A T : M.toStarSubalgebra)
    (hA : IsSelfAdjoint A) (hAT : A*T=0) : support M A*T=0 := by
  have ht : star T*A=0 := by simpa only [star_mul,hA.star_eq,star_zero] using congrArg star hAT
  have hs : star T*support M A=0 := by
    apply Subtype.ext
    exact mul_support_zero (star (T : H →L[ℂ] H)) (A : H →L[ℂ] H) (congrArg Subtype.val ht)
  simpa only [star_mul,star_star,(support_isProjection M A).isSelfAdjoint.star_eq,star_zero]
    using congrArg star hs

lemma eigen_one_projection (M : VonNeumannAlgebra H) (A : M.toStarSubalgebra)
    (hA : IsSelfAdjoint A) :
    IsStarProjection (1-support M (1-A)) ∧
      ∀ T : M.toStarSubalgebra, A*T=T ↔ (1-support M (1-A))*T=T := by
  have hD : IsSelfAdjoint (1-A) := (IsSelfAdjoint.one _).sub hA
  have hP := support_isProjection M (1-A)
  have hDP : (1-A)*support M (1-A)=1-A := by
    simpa only [star_mul,hD.star_eq,hP.isSelfAdjoint.star_eq] using congrArg star (support_mul M (1-A))
  have hAR : A*(1-support M (1-A))=1-support M (1-A) := by
    have hz : (1-A)*(1-support M (1-A))=0 := by rw [mul_sub,mul_one,hDP,sub_self]
    rw [sub_mul,one_mul,sub_eq_zero] at hz
    exact hz.symm
  refine ⟨hP.one_sub,fun T => ⟨?_,?_⟩⟩
  · intro ht
    have hz := support_mul_zero M (1-A) T hD (by rw [sub_mul,one_mul,ht,sub_self])
    rw [sub_mul,one_mul,hz,sub_zero]
  · intro ht
    calc
      A*T=A*((1-support M (1-A))*T) := by rw [ht]
      _=T := by rw [←mul_assoc,hAR,ht]

set_option maxHeartbeats 600000 in
theorem endpoint_defect (M : VonNeumannAlgebra H) (A E : M.toStarSubalgebra)
    (hA : 0≤A) (hE : IsStarProjection E) (hEA : E*A=A) :
    E-support M (E-A*A)=1-support M (1-A) := by
  let G := E-A*A
  let I := support M G
  let K := E-I
  let R := 1-support M (1-A)
  have hself : IsSelfAdjoint A := hA.isSelfAdjoint
  have hAE : A*E=A := by simpa only [star_mul,hself.star_eq,hE.isSelfAdjoint.star_eq] using congrArg star hEA
  have hG : IsSelfAdjoint G := by
    change star (E-A*A)=E-A*A
    simp only [star_sub,star_mul,hE.isSelfAdjoint.star_eq,hself.star_eq]
  have hEG : E*G=G := by dsimp only [G]; rw [mul_sub,hE.isIdempotentElem.eq,←mul_assoc,hEA]
  have hGE : G*E=G := by simpa only [star_mul,hG.star_eq,hE.isSelfAdjoint.star_eq] using congrArg star hEG
  have hiLe : I≤E := leftSupport_minimal (G : H →L[ℂ] H) (E : H →L[ℂ] H)
    (hE.map M.toStarSubalgebra.subtype) (congrArg Subtype.val hEG)
  have hI : IsStarProjection I := support_isProjection M G
  have hIE : I*E=I := (hI.le_iff_mul_eq_left hE).mp hiLe
  have hEI : E*I=I := (hI.le_iff_mul_eq_right hE).mp hiLe
  have hK : IsStarProjection K := hI.sub_of_mul_eq_left hE hIE
  have hEK : E*K=K := by dsimp only [K]; rw [mul_sub,hE.isIdempotentElem.eq,hEI]
  have hIG : I*G=G := support_mul M G
  have hGI : G*I=G := by simpa only [star_mul,hG.star_eq,hI.isSelfAdjoint.star_eq] using congrArg star hIG
  have hGK : G*K=0 := by dsimp only [K]; rw [mul_sub,hGE,hGI,sub_self]
  have ha2 : (A*A)*K=K := by
    change (E-A*A)*K=0 at hGK
    rw [sub_mul,hEK,sub_eq_zero] at hGK
    exact hGK.symm
  obtain ⟨u,hu⟩ := CStarAlgebra.isUnit_of_le (1:M.toStarSubalgebra) (le_add_of_nonneg_right hA)
  have hz : (1+A)*((A-1)*K)=0 := by
    calc
      _=(A*A)*K-K := by noncomm_ring
      _=0 := by rw [ha2,sub_self]
  have hv := congrArg (fun Z : M.toStarSubalgebra => (↑u⁻¹ : M.toStarSubalgebra)*Z) hz
  rw [←mul_assoc,←hu,u.inv_mul,one_mul,mul_zero] at hv
  have hAK : A*K=K := by simpa only [sub_mul,one_mul,sub_eq_zero] using hv
  obtain ⟨hR,hchar⟩ := eigen_one_projection M A hself
  have hAR : A*R=R := (hchar R).mpr hR.isIdempotentElem.eq
  have hRK : R*K=K := (hchar K).mp hAK
  have hER : E*R=R := by
    calc
      _=E*(A*R) := by rw [hAR]
      _=R := by rw [←mul_assoc,hEA,hAR]
  have hGR : G*R=0 := by dsimp only [G]; rw [sub_mul,hER,mul_assoc,hAR,hAR,sub_self]
  have hIR : I*R=0 := support_mul_zero M G R hG hGR
  have hKR : K*R=R := by dsimp only [K]; rw [sub_mul,hER,hIR,sub_zero]
  exact le_antisymm ((hK.le_iff_mul_eq_right hR).mpr hRK) ((hR.le_iff_mul_eq_right hK).mpr hKR)

end SynchronousBinary.VonNeumannOrder

namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pair_endpoint_traces (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : τ p=τ q) :
    τ (1-support M (1-(p-q)⁺))=τ (1-support M (1-(p-q)⁻)) := by
  obtain ⟨_,_,_,_,V,hVi,hVf,_,_,_,_,_⟩ := pair_polar_blocks M p q hp hq
  have hv := htr (star V) V
  rw [hVi,hVf] at hv
  have ht := support_trace_difference M τ htr p q hp hq
  rw [hpq,sub_self,sub_eq_zero] at ht
  rw [←endpoint_defect M (p-q)⁺ (support M (p-q)⁺) (CFC.posPart_nonneg _)
    (support_isProjection M _) (support_mul M _),
    ←endpoint_defect M (p-q)⁻ (support M (p-q)⁻) (CFC.negPart_nonneg _)
    (support_isProjection M _) (support_mul M _),map_sub,map_sub,ht,hv]

end SynchronousBinary.ProjectionDifference
