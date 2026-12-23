import SynchronousBinary.Shared.Analysis.OperatorTraceBounds
import Mathlib.Tactic.NoncommRing

/-! Trace-square identities for actual projections; no existence of a rounded projection is assumed as a conclusion. -/
noncomputable section
namespace SynchronousBinary.OperatorTrace
variable {A : Type*} [Ring A] [StarRing A]

lemma projection_product_square_trace (τ : A →+ ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P Q : A) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    τ (star (P*Q)*(P*Q))=τ (P*Q) := by
  rw [star_mul,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq]
  have he : (Q*P)*(P*Q)=Q*P*Q := by
    rw [mul_assoc,← mul_assoc P,hP.isIdempotentElem.eq,← mul_assoc]
  rw [he,htr (Q*P) Q,← mul_assoc,hQ.isIdempotentElem.eq,htr Q P]

lemma projection_pair_zero_of_faithful (τ : A →+ ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (P Q : A) (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hpq : τ (P*Q)=0) : P*Q=0 := by
  apply hfaith
  rw [projection_product_square_trace τ htr P Q hP hQ,hpq]

lemma projection_distance_trace (τ : A →+ ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P Q : A) (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    τ (star (P-Q)*(P-Q))=τ P+τ Q-2*τ (Q*P) := by
  have he : star (P-Q)*(P-Q)=P+Q-P*Q-Q*P := by
    rw [star_sub,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq]
    noncomm_ring [hP.isIdempotentElem.eq,hQ.isIdempotentElem.eq]
  rw [he,map_sub,map_sub,map_add,htr P Q]
  ring

lemma same_trace_supported_rounding (τ : A →+ ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (G G' D : A) (hG : IsStarProjection G) (hG' : IsStarProjection G')
    (ht : τ G'=τ G) (hs : G'*G=D*G) :
    τ (star (G-G')*(G-G'))=2*τ ((1-D)*G) := by
  rw [projection_distance_trace τ htr G G' hG hG',ht,hs,sub_mul,one_mul,map_sub]
  ring

end SynchronousBinary.OperatorTrace
