import SynchronousBinary.Tsirelson.GlobalCriticalOrbit
import SynchronousBinary.Tsirelson.SmoothTraceRemainder

/-! Lemma 12.2. The two diagonal compression identities (12.3)
and the sharp trace bound for the ambient linear term. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)

section Algebra
variable {A : Type*} [Ring A]

lemma compression {P R : A} (hp : P*P = P) (hr : R*R = R) :
    R*(P-R)*R = -(R*((P-R)*(P-R))*R) ∧
      (1-R)*(P-R)*(1-R) = (1-R)*((P-R)*(P-R))*(1-R) := by
  have he : (P-R)*(P-R) = (P-R) - R*(P-R) - (P-R)*R := by
    simp only [sub_mul,mul_sub,hp,hr]
    abel
  rw [he]
  generalize P-R = Z
  constructor
  · rw [mul_sub R (Z-R*Z),mul_sub R Z,← mul_assoc R R,hr,sub_self,zero_sub,neg_mul,
      mul_assoc R (Z*R), mul_assoc Z R,hr,neg_neg,mul_assoc]
  · have hl : (1-R)*R = 0 := by rw [sub_mul,one_mul,hr,sub_self]
    have hh : R*(1-R) = 0 := by rw [mul_sub,mul_one,hr,sub_self]
    rw [mul_sub (1-R) (Z-R*Z),mul_sub (1-R) Z,← mul_assoc (1-R) R,hl,zero_mul,
      sub_zero,sub_mul _ ((1-R)*(Z*R)),mul_assoc _ (Z*R),mul_assoc Z R,
      hh,mul_zero,mul_zero,sub_zero]

end Algebra

lemma trace_pair_bound (cyc : ∀ x y, τ (x*y) = τ (y*x)) (x y : B) :
    |(τ (x*y)).re| ≤ two τ x * two τ y := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (τ.toPreGNS (star x)) (τ.toPreGNS y)
  rw [PositiveLinearMap.preGNS_inner_def,PositiveLinearMap.ofPreGNS_toPreGNS,
    PositiveLinearMap.ofPreGNS_toPreGNS,star_star,preGNS_norm_star τ cyc] at h
  exact (Complex.abs_re_le_norm _).trans h

lemma trace_first_identity (cyc : ∀ x y, τ (x*y) = τ (y*x))
    {P R G : B} (hp : IsStarProjection P) (hr : IsStarProjection R) (hc : Commute G R) :
    τ (G * (P-R)) = τ (G * (1-R-R) * ((P-R)*(P-R))) := by
  let Z := P-R
  have hz : Z*Z = Z-R*Z-Z*R := by
    simp only [Z,mul_sub,sub_mul,hp.isIdempotentElem.eq,hr.isIdempotentElem.eq]
    abel
  have h₁ : τ (G * (Z*R)) = τ (G * (R*Z)) := by
    rw [← mul_assoc,cyc,← mul_assoc,← hc.eq,mul_assoc]
  have h₂ : τ (G * (R * (Z*R))) = τ (G * (R*Z)) := by
    rw [← mul_assoc R Z,← mul_assoc G _ R,cyc,← mul_assoc,← hc.eq,mul_assoc G,
      ← mul_assoc R R,hr.isIdempotentElem.eq]
  change τ (G*Z) = τ (G*(1-R-R)*(Z*Z))
  rw [mul_assoc,hz,sub_mul,sub_mul,one_mul,mul_sub R (Z-R*Z) (Z*R),mul_sub R Z (R*Z),← mul_assoc R R,
    hr.isIdempotentElem.eq,sub_self,zero_sub]
  simp only [mul_sub,mul_neg,map_sub,map_neg,h₁,h₂]
  abel

lemma trace_first_bound [Nontrivial B] (cyc : ∀ x y, τ (x*y) = τ (y*x))
    {P R G : B} (hp : IsStarProjection P) (hr : IsStarProjection R) (hc : Commute G R) :
    |(τ (G * (P-R))).re| ≤ ‖G‖ * two τ (P-R)^2 := by
  have hnorm : ‖1-R-R‖ ≤ 1 := by
    have he : 1-R-R = -reflect R := by unfold reflect; module
    have h := CStarRing.norm_star_mul_self (x := reflect R)
    rw [(reflect_adj hr).star_eq,reflect_sq hr,norm_one] at h
    rw [he,norm_neg]
    nlinarith
  rw [trace_first_identity τ cyc hp hr hc, ← mul_assoc]
  apply (trace_pair_bound τ cyc _ _).trans
  rw [_root_.sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (traceTwoNorm_mul_left τ _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hnorm)) (norm_nonneg _))

end SynchronousBinary.Tsirelson.GlobalCritical
