import SynchronousBinary.Shared.Projections.ProjectionAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Tactic.LinearCombination

/-! Equal-trace projections have equal positive/negative square traces. The proof
uses the invertible 1+|p-q| and does not assume a two-projection decomposition. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ProjectionDifference
open scoped ComplexOrder CStarAlgebra
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem trace_mul_abs (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (H S : A) (hH : IsSelfAdjoint H) (hanti : S*H= -(H*S))
    (hS : S*S=1-H*H) : τ (H*CFC.abs H)=τ H := by
  let R := CFC.abs H
  have hRR : R*R=H*H := by simpa only [hH.star_eq] using CFC.abs_mul_abs H
  have hSHH : Commute (H*H) S := by
    show (H*H)*S=S*(H*H)
    calc
      _= -(H*(S*H)) := by rw [hanti,mul_neg,neg_neg,mul_assoc]
      _= -(H*S)*H := by simp only [mul_assoc,neg_mul]
      _=S*(H*H) := by rw [←hanti,mul_assoc]
  have hRS : Commute R S := by
    change Commute (CFC.sqrt (star H*H)) S
    rw [hH.star_eq]
    exact hSHH.cfcₙ_nnreal NNReal.sqrt
  have hu : IsUnit (1+R) := CStarAlgebra.isUnit_of_le (1:A)
    (le_add_of_nonneg_right (CFC.abs_nonneg H))
  obtain ⟨u,hu⟩ := hu
  let K : A := ↑u⁻¹
  have hUK : (1+R)*K=1 := hu ▸ u.mul_inv
  have hKS : Commute K S := (hu.symm ▸ (Commute.one_left S).add_left hRS).units_inv_left
  have hfact : H*(S*S)*K=H*(1-R) := by
    have hf : S*S=(1-R)*(1+R) := by rw [hS]; noncomm_ring [hRR]
    rw [hf,mul_assoc,mul_assoc,hUK,mul_one]
  have ht : τ (H*(S*S)*K)= -τ (H*(S*S)*K) := by
    calc
      _=τ ((H*S*K)*S) := by congr 1; rw [mul_assoc (H*S),hKS.eq]; simp only [mul_assoc]
      _=τ (S*(H*S*K)) := htr _ _
      _=τ (-(H*(S*S)*K)) := by congr 1; rw [←mul_assoc,←mul_assoc,hanti]; simp only [neg_mul,mul_assoc]
      _= -τ (H*(S*S)*K) := map_neg τ _
  have hz : τ (H*(1-R))=0 := by rw [←hfact]; linear_combination (1/2:ℂ)*ht
  rw [mul_sub,mul_one,map_sub,sub_eq_zero] at hz
  exact hz.symm

theorem square_trace_balance (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q) (he : τ p=τ q) :
    τ ((p-q)⁺*(p-q)⁺)=τ ((p-q)⁻*(p-q)⁻) ∧
      τ ((p-q)⁻*(p-q)⁻)=(1/2:ℂ)*τ ((p-q)*(p-q)) := by
  let H := p-q
  have hH : IsSelfAdjoint H := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  have hanti : (p+q-1)*H= -(H*(p+q-1)) := by
    simpa only [neg_mul] using difference_anticommute p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have hs := difference_square p q hp.isIdempotentElem.eq hq.isIdempotentElem.eq
  have ht := trace_mul_abs τ htr H (p+q-1) hH hanti hs
  have hzero : τ H=0 := by simp only [H,map_sub,he,sub_self]
  have habs : H*CFC.abs H=H⁺*H⁺-H⁻*H⁻ := by
    nth_rw 1 [←CFC.posPart_sub_negPart H hH]
    rw [←CFC.posPart_add_negPart H hH]
    noncomm_ring [CFC.posPart_mul_negPart H,CFC.negPart_mul_posPart H]
  have hsq : H*H=H⁺*H⁺+H⁻*H⁻ := by
    nth_rw 1 2 [←CFC.posPart_sub_negPart H hH]
    noncomm_ring [CFC.posPart_mul_negPart H,CFC.negPart_mul_posPart H]
  rw [habs,map_sub,hzero,sub_eq_zero] at ht
  refine ⟨ht,?_⟩
  change τ (H⁻*H⁻)=(1/2:ℂ)*τ (H*H)
  rw [hsq,map_add,ht]
  ring

end SynchronousBinary.ProjectionDifference
