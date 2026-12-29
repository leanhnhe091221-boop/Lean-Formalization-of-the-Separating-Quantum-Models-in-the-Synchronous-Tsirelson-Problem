import SynchronousBinary.Tsirelson.ScalarTree

/-! ## Orthogonal word coordinates -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
variable {c : I → ℝ} {H η : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

structure Frame (c : I → ℝ) (H η : ℝ) (A : Type*) [Ring A] [StarRing A] [Algebra ℝ A]
    [Fintype (Lower c H)] [Fintype (TopWord c H)] where
  hc : ∀ i, 0 < c i
  hH : 0 < H
  hη : 0 < η
  p : A
  e : A
  ep : IsStarProjection e
  pp : IsStarProjection p
  V : List I → A
  root : V [] = e
  left : ∀ w, p * V w = V w
  right : ∀ w, V w * e = V w
  past : ∀ w, H < cost c w → V w = 0
  copy : ∀ w, cost c w < H → star (V w) * V w = e
  orth : ∀ w v, cost c w < H → w ≠ v → star (V w) * V v = 0
  total : (∑ u : Lower c H, V u.val * star (V u.val)) +
    (∑ t : TopWord c H, V t.val * star (V t.val)) = p
  trace_top : (∑ t : TopWord c H, star (V t.val) * V t.val) = η • e

namespace Frame
variable (F : Frame c H η A)

def U (t : TopWord c H) := star (F.V t.val)
def Q := blocks F.U

lemma Q_apply (u v : TopWord c H) : F.Q u v = star (F.V u.val) * F.V v.val := by
  simp [Q,blocks,U]

lemma Q_corner (u v : TopWord c H) : F.e * F.Q u v * F.e = F.Q u v := by
  have h : F.e * star (F.V u.val) = star (F.V u.val) := by
    simpa only [star_mul,F.ep.isSelfAdjoint.star_eq] using congrArg star (F.right u.val)
  rw [F.Q_apply, ← mul_assoc, h, mul_assoc, F.right]

lemma Q_trace : (∑ t, F.Q t t) = η • F.e := by simp only [F.Q_apply, F.trace_top]

lemma top_outer (t : TopWord c H) :
    (∑ u : TopWord c H, F.V u.val * star (F.V u.val)) * F.V t.val = F.V t.val := by
  have z : (∑ u : Lower c H, F.V u.val * star (F.V u.val)) * F.V t.val = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    have ne : u.val ≠ t.val := fun h => u.property.ne ((congrArg (cost c) h).trans t.property)
    rw [mul_assoc, F.orth _ _ u.property ne, mul_zero]
  have h := congrArg (fun x => x * F.V t.val) F.total
  simpa only [add_mul, z, zero_add, F.left] using h

lemma Q_projection : IsStarProjection F.Q := by
  let B := ∑ u : TopWord c H, F.V u.val * star (F.V u.val)
  have support : ∀ t, F.U t * B = F.U t := by
    intro t
    simpa only [B,U,star_mul,star_sum,star_star] using congrArg star (F.top_outer t)
  exact (projection_of_column F.U B F.e η support F.Q_trace
    (by simp only [Y, U, star_star, B])).1

lemma right_p (w : List I) : star (F.V w) * F.p = star (F.V w) := by
  simpa only [star_mul, F.pp.isSelfAdjoint.star_eq] using congrArg star (F.left w)

lemma root_left : F.p * F.e = F.e := by simpa only [F.root] using F.left []
lemma root_right : F.e * F.p = F.e := by
  simpa only [star_mul, F.pp.isSelfAdjoint.star_eq,F.ep.isSelfAdjoint.star_eq]
    using congrArg star F.root_left

lemma root_orth {w : List I} (h : [] ≠ w) : F.e * F.V w = 0 := by
  simpa only [F.root,F.ep.isSelfAdjoint.star_eq] using F.orth [] w F.hH h

lemma diff_cost (u v : List I) (h : cost c u ≠ cost c v) : star (F.V u) * F.V v = 0 := by
  by_cases hu : cost c u < H
  · exact F.orth _ _ hu (fun e => h (congrArg (cost c) e))
  by_cases hv : cost c v < H
  · simpa only [star_mul, star_star, star_zero] using
      congrArg star (F.orth v u hv (fun e => h (congrArg (cost c) e.symm)))
  rcases lt_or_gt_of_ne h with h | h
  · rw [F.past v ((le_of_not_gt hu).trans_lt h),mul_zero]
  · rw [F.past u ((le_of_not_gt hv).trans_lt h),star_zero,zero_mul]

end Frame
end SynchronousBinary.Tsirelson.ScalarTrace
