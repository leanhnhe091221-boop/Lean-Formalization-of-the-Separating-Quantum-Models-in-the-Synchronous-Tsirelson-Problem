import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder
import SynchronousBinary.Shared.Traces.OperatorSupportOrder
import SynchronousBinary.Shared.Projections.ProjectionDifferenceTrace
import Mathlib.Tactic.Module

/-! The positive/negative support trace difference of p-q equals trace(p-q).
This uses actual range supports and anticommutation, not a spectral pairing premise. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra

section Algebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma trace_mul_of_square_complement (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (K R S : A) (hR : 0≤R)
    (hRS : Commute R S) (hS : S*S=1-R*R) (hanti : S*K= -(K*S)) :
    τ (K*R)=τ K := by
  obtain ⟨u,hu⟩ := CStarAlgebra.isUnit_of_le (1:A) (le_add_of_nonneg_right hR)
  let L : A := ↑u⁻¹
  have hUL : (1+R)*L=1 := hu ▸ u.mul_inv
  have hLS : Commute L S := (hu.symm ▸ (Commute.one_left S).add_left hRS).units_inv_left
  have hfact : K*(S*S)*L=K*(1-R) := by
    have hf : S*S=(1-R)*(1+R) := by rw [hS]; noncomm_ring
    rw [hf,mul_assoc,mul_assoc,hUL,mul_one]
  have ht : τ (K*(S*S)*L)= -τ (K*(S*S)*L) := by
    calc
      _=τ ((K*S*L)*S) := by congr 1; rw [mul_assoc (K*S),hLS.eq]; simp only [mul_assoc]
      _=τ (S*(K*S*L)) := htr _ _
      _=τ (-(K*(S*S)*L)) := by congr 1; rw [←mul_assoc,←mul_assoc,hanti]; simp only [neg_mul,mul_assoc]
      _= -τ (K*(S*S)*L) := map_neg τ _
  have hz : τ (K*(1-R))=0 := by rw [←hfact]; linear_combination (1/2:ℂ)*ht
  rw [mul_sub,mul_one,map_sub,sub_eq_zero] at hz
  exact hz.symm

lemma parts_intertwine (H S : A) (hH : IsSelfAdjoint H)
    (hanti : S*H= -(H*S)) (hRS : Commute (CFC.abs H) S) :
    S*H⁺=H⁻*S ∧ S*H⁻=H⁺*S := by
  have hp : H⁺=(1/2:ℂ) • (CFC.abs H+H) := by
    calc
      _=(1/2:ℂ) • ((H⁺+H⁻)+(H⁺-H⁻)) := by module
      _=_ := by rw [CFC.posPart_add_negPart H hH,CFC.posPart_sub_negPart H hH]
  have hn : H⁻=(1/2:ℂ) • (CFC.abs H-H) := by
    calc
      _=(1/2:ℂ) • ((H⁺+H⁻)-(H⁺-H⁻)) := by module
      _=_ := by rw [CFC.posPart_add_negPart H hH,CFC.posPart_sub_negPart H hH]
  constructor
  · rw [hp,hn,mul_smul_comm,smul_mul_assoc,mul_add,sub_mul,←hRS.eq,hanti]
    module
  · rw [hp,hn,mul_smul_comm,smul_mul_assoc,mul_sub,add_mul,←hRS.eq,hanti]
    module

end Algebra

open VonNeumannOrder OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem support_trace_difference (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q) :
    τ (support M (p-q)⁺)-τ (support M (p-q)⁻)=τ p-τ q := by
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
  have hKR : (E-F)*R=D := by
    change (E-F)*CFC.abs D=D
    rw [←CFC.posPart_add_negPart D hD,sub_mul,mul_add,mul_add,hEA,hEN,hFA,hFN]
    simpa only [add_zero,zero_add] using CFC.posPart_sub_negPart D hD
  have hK : S*(E-F)= -((E-F)*S) := by
    calc
      _=S*E-S*F := mul_sub S E F
      _=F*S-E*S := by rw [hSE,hSF]
      _=_ := by noncomm_ring
  have ht := trace_mul_of_square_complement τ htr (E-F) R S (CFC.abs_nonneg D) hRS hSS hK
  rw [hKR,map_sub] at ht
  simpa only [map_sub] using ht.symm

end SynchronousBinary.ProjectionDifference
