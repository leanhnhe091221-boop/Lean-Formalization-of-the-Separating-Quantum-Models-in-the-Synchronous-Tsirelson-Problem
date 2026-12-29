import SynchronousBinary.Tsirelson.ScalarFrame

/-! ## Normalized shifts on a word frame -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

/-- Product on a corner with unit p. -/
def walk (S : I → A) (p : A) : List I → A
  | [] => p
  | i :: w => S i * walk S p w

omit [StarRing A] [Algebra ℝ A] in
lemma walk_snoc (S : I → A) (p : A) (h : ∀ i, S i * p = S i) (h' : ∀ i, p * S i = S i)
    (w : List I) (i : I) : walk S p (w ++ [i]) = walk S p w * S i := by
  induction w with
  | nil => simp only [List.nil_append,walk,h,h']
  | cons j l ih => rw [List.cons_append, walk, ih, walk, mul_assoc]

namespace Frame
variable (F : Frame c H η A)

def shift (i : I) : A :=
  ∑ u : Lower c H, F.V (i :: u.val) * star (F.V u.val)

lemma shift_p (i : I) : F.shift i * F.p = F.shift i := by
  simp only [shift, Finset.sum_mul, mul_assoc, F.right_p]

lemma p_shift (i : I) : F.p * F.shift i = F.shift i := by
  simp only [shift, Finset.mul_sum, ← mul_assoc, F.left]

lemma e_shift (i : I) : F.e * F.shift i = 0 := by
  rw [shift, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro u _
  rw [← mul_assoc, F.root_orth (by simp), zero_mul]

lemma shift_V (i : I) (v : List I) : F.shift i * F.V v = F.V (i :: v) := by
  classical
  rw [shift, Finset.sum_mul]
  by_cases hv : cost c v < H
  · rw [Finset.sum_eq_single (⟨v,hv⟩ : Lower c H)]
    · change F.V (i :: v) * star (F.V v) * F.V v = _
      rw [mul_assoc, F.copy _ hv, F.right]
    · intro u _ ne
      rw [mul_assoc, F.orth _ _ u.property (fun h => ne (Subtype.ext h)), mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [F.past (i :: v) (by rw [cost_cons]; linarith [F.hc i])]
    apply Finset.sum_eq_zero
    intro u _
    have ne : u.val ≠ v := fun h => hv (h ▸ u.property)
    rw [mul_assoc, F.orth _ _ u.property ne, mul_zero]

lemma shift_outer (i : I) : F.shift i * star (F.shift i) =
    ∑ u : Lower c H, F.V (i :: u.val) * star (F.V (i :: u.val)) := by
  have h : star (F.shift i) =
      ∑ u : Lower c H, F.V u.val * star (F.V (i :: u.val)) := by
    simp only [shift, star_sum,star_mul,star_star]
  rw [h, Finset.mul_sum]
  simp only [← mul_assoc, F.shift_V]

lemma ext_on_words (x y : A) (xp : x * F.p = x) (yp : y * F.p = y)
    (eq : ∀ w, x * F.V w = y * F.V w) : x = y := by
  calc
    _ = x * F.p := xp.symm
    _ = y * F.p := by rw [← F.total]; simp only [mul_add, Finset.mul_sum, ← mul_assoc, eq]
    _ = _ := yp

lemma walk_p (u : List I) : walk F.shift F.p u * F.p = walk F.shift F.p u := by
  induction u with
  | nil => exact F.pp.isIdempotentElem.eq
  | cons i l ih => rw [walk,mul_assoc,ih]

lemma p_walk (u : List I) : F.p * walk F.shift F.p u = walk F.shift F.p u := by
  cases u with
  | nil => exact F.pp.isIdempotentElem.eq
  | cons i l => rw [walk,← mul_assoc,F.p_shift]

lemma walk_V (u v : List I) : walk F.shift F.p u * F.V v = F.V (u ++ v) := by
  induction u with
  | nil => exact F.left _
  | cons i l ih => rw [walk,mul_assoc,ih,F.shift_V,List.cons_append]

lemma walk_e (u : List I) : walk F.shift F.p u * F.e = F.V u := by
  simpa only [F.root,List.append_nil] using F.walk_V u []

lemma walk_past (u : List I) (h : H < cost c u) : walk F.shift F.p u = 0 := by
  apply F.ext_on_words _ _ (F.walk_p _) (zero_mul _)
  intro v
  rw [F.walk_V, F.past _ (by rw [cost_append]; linarith [cost_nonneg c F.hc v]), zero_mul]

lemma walk_top (t : TopWord c H) : walk F.shift F.p t.val = F.V t.val := by
  apply F.ext_on_words _ _ (F.walk_p _) (by
    rw [← F.right t.val, mul_assoc, F.root_right])
  intro v
  by_cases h : v = []
  · subst v
    rw [F.root, F.walk_e, F.right]
  have hv := (cost_nonneg c F.hc v).lt_of_ne (Ne.symm (mt (cost_zero_iff F.hc v).mp h))
  have he : F.e * F.V v = 0 := F.root_orth (Ne.symm h)
  rw [F.walk_V,F.past _ (by rw [cost_append,t.property]; exact lt_add_of_pos_right _ hv),
    ← F.right t.val, mul_assoc,he,mul_zero]

variable [Fintype I]
lemma shift_row : (∑ i, F.shift i * star (F.shift i)) = F.p - F.e := by
  have h := split_cons F.hc F.hH (fun w => F.V w * star (F.V w))
    (fun w hw => by rw [F.past w hw, zero_mul])
  rw [F.total, F.root, F.ep.isSelfAdjoint.star_eq,F.ep.isIdempotentElem.eq] at h
  simp_rw [F.shift_outer]
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h.symm)

end Frame
end SynchronousBinary.Tsirelson.ScalarTrace
