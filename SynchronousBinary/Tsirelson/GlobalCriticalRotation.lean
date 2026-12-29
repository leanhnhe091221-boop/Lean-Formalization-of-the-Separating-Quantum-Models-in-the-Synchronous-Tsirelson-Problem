import SynchronousBinary.Tsirelson.GlobalCriticalRepair
import SynchronousBinary.Tsirelson.ResponseCayley

/-! Lemma 12.3. Uniform first-order insertion on the projection manifold.
The commutator is evaluated at a nearby point in tracial norm. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)
open Response

omit [PartialOrder B] [StarOrderedRing B] in
lemma denominator_unit {x : B} (hx : ‖x‖ ≤ 1) : IsUnit (denom x) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul]
  norm_num
  linarith

omit [PartialOrder B] [StarOrderedRing B] in
lemma resolv_control [Nontrivial B] {x : B} (hx : ‖x‖ ≤ 1) :
    ‖resolv x‖ ≤ 2 ∧ ‖resolv x - 1‖ ≤ ‖x‖ := by
  have he : denom x * resolv x = 1 := Ring.mul_inverse_cancel _ (denominator_unit hx)
  have hd : resolv x - 1 = (1/2:ℝ) • x * resolv x := by
    conv_lhs => rhs; rw [← he]
    rw [denom,sub_mul,one_mul]
    abel
  have hq : ‖resolv x - 1‖ ≤ 1/2 * ‖x‖ * ‖resolv x‖ := by
    rw [hd]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul]
    norm_num
  have hs := mul_le_mul_of_nonneg_right hx (norm_nonneg (resolv x))
  have hh := norm_le_norm_sub_add (resolv x) 1
  rw [norm_one] at hh
  have ht : ‖resolv x‖ ≤ 2 := by linarith
  exact ⟨ht,by linarith [mul_le_mul_of_nonneg_left ht (norm_nonneg x)]⟩

omit [PartialOrder B] [StarOrderedRing B] in
lemma twirl_control [Nontrivial B] {x P : B} (hx : ‖x‖ ≤ 1) (hp : ‖P‖ ≤ 1) :
    ‖twirl x P - P‖ ≤ 3 * ‖x‖ := by
  have h := resolv_control hx
  have h' := resolv_control (show ‖-x‖ ≤ 1 by rwa [norm_neg])
  rw [norm_neg] at h'
  have hP (a : B) : ‖a*P‖ ≤ ‖a‖ := (norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hp)
  have he : twirl x P - P =
      (resolv x - 1)*P*resolv (-x) + P*(resolv (-x)-1) := by
    unfold twirl
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul
    ((hP _).trans h.2) h'.1 (norm_nonneg _) (norm_nonneg _))) ((norm_mul_le _ _).trans
      (mul_le_mul hp h'.2 (norm_nonneg _) (by norm_num)))).trans ?_
  linarith

lemma bracket_control (cyc : ∀ a b, τ (a*b) = τ (b*a)) (x y : B) :
    two τ (bracket x y) ≤ 2*‖x‖*two τ y := by
  rw [two_mul,add_mul]
  exact (two_sub τ _ _).trans (add_le_add (traceTwoNorm_mul_left τ _ _)
    (preGNS_norm_mul_right τ cyc _ _))

omit [PartialOrder B] [StarOrderedRing B] in
lemma tangent_bracket {W R : B} (hR : IsStarProjection R) (h : W*R + R*W = W) (t : ℝ) :
    bracket (t • (W*R - R*W)) R = t • W := by
  have he := congrArg (fun a => R*a) h
  change R * (W*R + R*W) = R * W at he
  rw [mul_add,←mul_assoc,←mul_assoc R R,hR.isIdempotentElem.eq] at he
  have hz : R*W*R = 0 := add_right_cancel (he.trans (zero_add _).symm)
  rw [bracket,smul_mul_assoc,mul_smul_comm,←smul_sub,sub_mul,mul_sub,
    mul_assoc W R R,←mul_assoc R W R,←mul_assoc R R W,hR.isIdempotentElem.eq,hz,
    sub_zero,zero_sub,sub_neg_eq_add,h]

theorem rotate_estimate (C : ℝ) (hc : 1 ≤ C) :
    ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧
      ∀ {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
        (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
        ∀ P R W : B, IsStarProjection P → IsStarProjection R →
        IsSelfAdjoint W → W*R + R*W = W → ‖W‖ ≤ C →
        ∀ t : ℝ, 0 < t → t < ε → two τ (P-R) ≤ C*t →
        ∃ Z : B, IsStarProjection Z ∧ two τ (Z-R-((P-R) + t • W)) ≤ A*t^2 := by
  have hc' : 0 < C := by linarith
  refine ⟨28*C^2,1/(2*C),by positivity,by positivity,?_⟩
  intro B _ _ _ _ τ hτ cyc P R W hp hr hw ht hW t ht₀ ht₁ hd
  let x := t • (W*R - R*W)
  have hs : star x = -x := by
    simp only [x,star_smul,star_trivial,star_sub,star_mul,hw.star_eq,
      hr.isSelfAdjoint.star_eq,←smul_neg,neg_sub]
  have hx : ‖x‖ ≤ 2*C*t := by
    unfold x
    rw [norm_smul, Real.norm_of_nonneg ht₀.le,mul_comm (2*C)]
    apply mul_le_mul_of_nonneg_left _ ht₀.le
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hr.norm_le _)).trans hW))
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hr.norm_le _)).trans hW)))
  have hx' : ‖x‖ ≤ 1 := hx.trans (by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*C)).mp ht₁).le)
  have h : Response.Regular x :=
    ⟨denominator_unit hx',denominator_unit (by rwa [norm_neg])⟩
  refine ⟨Response.rotate x P,⟨?_,?_⟩,?_⟩
  · rw [IsIdempotentElem,rotate_mul h,hp.isIdempotentElem.eq]
  · rw [IsSelfAdjoint,star_rotate hs,hp.isSelfAdjoint.star_eq]
  have hy : two τ (twirl x P - R) ≤ 7*C*t := by
    refine (two_tri τ _ P _).trans ?_
    have ht' := (traceTwoNorm_le τ hτ _).trans (twirl_control hx' (hp.norm_le _))
    unfold two at *
    linarith
  have he : Response.rotate x P - R - (P-R + t • W) =
      bracket x (twirl x P - R) := by
    have h₁ : bracket x R = t • W := tangent_bracket hr ht t
    have h₂ := rotate_sub h P
    unfold bracket at h₁ h₂ ⊢
    rw [mul_sub,sub_mul,←h₁,show Response.rotate x P = _ from sub_eq_iff_eq_add.mp h₂]
    abel
  rw [he]
  refine (bracket_control τ cyc _ _).trans ?_
  calc
    _ ≤ 2*(2*C*t)*(7*C*t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy (norm_nonneg _) (by positivity)
    _ = _ := by ring

end SynchronousBinary.Tsirelson.GlobalCritical
