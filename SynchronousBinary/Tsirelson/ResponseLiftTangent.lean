import SynchronousBinary.Tsirelson.ResponseAlgebra
import SynchronousBinary.Tsirelson.ResponseLiftScore
import SynchronousBinary.Tsirelson.GlobalCriticalFirst

/-! From the linearized commutator equation to tangent duality,
with the normal contribution bounded quadratically. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
section Algebra
variable {A : Type*} [Ring A]

lemma normal_commutator {R G w : A} (hr : R*R = R) (hg : Commute G R)
    (hw : R*w + w*R = w) :
    bracket (G*(1-R-R)*w + w*(G*(1-R-R))) R = bracket G w := by
  let d := 1-R-R
  have hd : d*d = 1 := by unfold d; noncomm_ring [hr]
  have hgd : G*d = d*G := by unfold d; noncomm_ring [hg.eq]
  have hdr : d*R = R*d := by unfold d; noncomm_ring
  have ht : w*R = w - R*w := eq_sub_of_add_eq' hw
  have he : w*R - R*w = d*w := by unfold d; rw [ht]; noncomm_ring
  have hf : d*w = -(w*d) := by unfold d; noncomm_ring [ht]
  have hc : G*d*R = R*(G*d) := by rw [mul_assoc,hdr,← mul_assoc,hg.eq,mul_assoc]
  change bracket (G*d*w + w*(G*d)) R = _
  calc
    _ = G*d*(w*R-R*w) + (w*R-R*w)*(G*d) := by
      unfold bracket
      linear_combination (norm := noncomm_ring) hc * w + w * hc
    _ = G*w - w*G := by
      rw [he,mul_assoc G d (d*w),← mul_assoc d d w,hd,one_mul,hf,hgd,neg_mul,
        mul_assoc w d (d*G),←mul_assoc d d G,hd,one_mul,sub_eq_add_neg]
    _ = _ := rfl

variable [Algebra ℝ A]

def action (c : Moments (Fin 4)) (R G w : Fin 4 → A) (i : Fin 4) :=
  (∑ j, w j) + (∑ j, c i j • w j) +
    (G i*(1-R i-R i)*w i + w i*(G i*(1-R i-R i)))

lemma action_commutes (c : Moments (Fin 4)) (R G w : Fin 4 → A) (g : A)
    (hr : ∀ i, R i*R i = R i) (hg : ∀ i, Commute (G i) (R i))
    (hw : ∀ i, R i*w i + w i*R i = w i)
    (he : ∀ i, bracket ((∑ j, w j) + (∑ j, c i j • w j) - g) (R i) +
      bracket (G i) (w i) = 0) (i : Fin 4) :
    Commute (action c R G w i - g) (R i) := by
  apply sub_eq_zero.mp
  change bracket (action c R G w i - g) (R i) = 0
  rw [action,add_sub_right_comm]
  rw [← he i,← normal_commutator (hr i) (hg i) (hw i)]
  unfold bracket
  rw [add_mul,mul_add]
  abel

end Algebra

open GlobalCritical Rigid.LinearRepair TracialUltrapower
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] (τ : B →ₚ[ℂ] ℂ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a))
include cyc

lemma vanish_tangent {R M w : B} (hr : R*R = R) (hc : Commute M R)
    (hw : R*w + w*R = w) :
    τ (M*w) = 0 := by
  let u := bracket w R
  have he : bracket u R = w := tangent_generator R w hr hw
  calc
    _ = τ (M * (u * R - R * u)) := congrArg (fun x => τ (M*x)) he.symm
    _ = 0 := by rw [mul_sub,map_sub,←mul_assoc,cyc (M*u) R,←mul_assoc R M u,
      ←hc.eq,mul_assoc,sub_self]

lemma action_pair {R M W : Fin 4 → B} {g : B} (hr : ∀ i, R i*R i = R i)
    (hc : ∀ i, Commute (M i - g) (R i))
    (hw : ∀ i, R i*W i + W i*R i = W i) :
    ∑ i, (τ (M i*W i)).re = (τ (g * ∑ i, W i)).re := by
  rw [Finset.mul_sum,map_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := vanish_tangent τ cyc (hr i) (hc i) (hw i)
  rw [sub_mul,map_sub,sub_eq_zero] at hv
  rw [hv]

variable [StarOrderedRing B] [Nontrivial B]

lemma action_error {R M P : Fin 4 → B} {g : B} (hr : ∀ i, IsStarProjection (R i))
    (hc : ∀ i, Commute (M i - g) (R i))
    (hp : ∀ i, IsStarProjection (P i)) :
    |(∑ i, (τ (M i*(P i-R i))).re) - (τ (g * ∑ i, (P i-R i))).re| ≤
      ∑ i, ‖M i - g‖ * two τ (P i-R i)^2 := by
  rw [Finset.mul_sum,map_sum,Complex.re_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [sub_mul,map_sub,Complex.sub_re] using
    trace_first_bound τ cyc (hp i) (hr i) (hc i)

end SynchronousBinary.Tsirelson.Response.Lift
