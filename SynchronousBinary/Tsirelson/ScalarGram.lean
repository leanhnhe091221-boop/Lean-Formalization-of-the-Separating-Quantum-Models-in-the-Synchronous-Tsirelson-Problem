import SynchronousBinary.Tsirelson.ScalarShift

/-! ## The positive solution of the row recursion
Using the finite sum of the Gram operators of all walks simultaneously
solves all energy levels of (8.4). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

namespace Frame
variable (F : Frame c H η A)

def gram (w : List I) := star (walk F.shift F.p w) * walk F.shift F.p w

def D := (∑ u : Lower c H, F.gram u.val) + (∑ t : TopWord c H, F.gram t.val)

def G (u v : List I) := star (F.V u) * F.D * F.V v

lemma gram_nil : F.gram [] = F.p := by
  rw [gram, walk, F.pp.isSelfAdjoint.star_eq, F.pp.isIdempotentElem.eq]

lemma gram_top : (∑ t : TopWord c H, F.gram t.val) = η • F.e := by
  simp only [gram, F.walk_top, F.trace_top]

lemma gram_p (u : List I) : F.gram u * F.p = F.gram u := by
  rw [gram, mul_assoc, F.walk_p]

lemma gram_e (u : Lower c H) : F.gram u.val * F.e = F.e := by
  have he : star (F.V u.val) * walk F.shift F.p u.val = F.e := by
    apply F.ext_on_words _ _ (by rw [mul_assoc, F.walk_p]) F.root_right
    intro w
    rw [mul_assoc,F.walk_V]
    by_cases h : w = []
    · subst w
      rw [List.append_nil,F.copy _ u.property, F.root, F.ep.isIdempotentElem.eq]
    have hne : u.val ≠ u.val ++ w := by
      intro he
      exact h (List.append_cancel_left (by rw [List.append_nil]; exact he.symm : u.val ++ w = u.val ++ []))
    rw [F.orth _ _ u.property hne, F.root_orth (Ne.symm h)]
  have h := congrArg star he
  simp only [star_mul,star_star,F.ep.isSelfAdjoint.star_eq] at h
  rw [gram,mul_assoc,F.walk_e,h]

lemma D_eq : F.D = (∑ u : Lower c H, F.gram u.val) + η • F.e := by rw [D,F.gram_top]

lemma D_p : F.D * F.p = F.D := by simp only [D,add_mul,Finset.sum_mul,F.gram_p]

lemma D_e : F.D * F.e = (Fintype.card (Lower c H) + η) • F.e := by
  rw [F.D_eq,add_mul,Finset.sum_mul,smul_mul_assoc,F.ep.isIdempotentElem.eq,add_smul]
  simp only [F.gram_e, Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

lemma G_past_left {u : List I} (hu : H < cost c u) (v : List I) :
    F.G u v = 0 := by rw [G,F.past _ hu,star_zero,zero_mul,zero_mul]

lemma G_past_right (u : List I) {v : List I} (hv : H < cost c v) :
    F.G u v = 0 := by rw [G,F.past _ hv,mul_zero]

lemma G_expand (u v : List I) :
    F.G u v =
      (∑ w : Lower c H, star (F.V (w.val ++ u)) * F.V (w.val ++ v)) +
      (∑ t : TopWord c H, star (F.V (t.val ++ u)) * F.V (t.val ++ v)) := by
  have h (w) : star (F.V u) * F.gram w * F.V v =
      star (F.V (w ++ u)) * F.V (w ++ v) := by
    rw [← F.walk_V,← F.walk_V w v,star_mul,gram]
    simp only [mul_assoc]
  simp only [G,D,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,h]

lemma G_cost (u v : List I) (ne : cost c u ≠ cost c v) : F.G u v = 0 := by
  have h (w) : cost c (w ++ u) ≠ cost c (w ++ v) := by simp [ne]
  rw [F.G_expand]
  simp only [fun w => F.diff_cost _ _ (h w), Finset.sum_const_zero,zero_add]

variable [Fintype I]

lemma D_rec : F.D = F.p + ∑ i, star (F.shift i) * F.D * F.shift i := by
  have zero (w) (hw : H < cost c w) : F.gram w = 0 := by
    rw [gram,F.walk_past _ hw,mul_zero]
  have h (w : List I) (i) :
      F.gram (w ++ [i]) = star (F.shift i) * F.gram w * F.shift i := by
    rw [gram, walk_snoc _ _ F.shift_p F.p_shift, star_mul, gram]
    simp only [mul_assoc]
  have he (i : I) : star (F.shift i) * F.D * F.shift i =
      ∑ u : Lower c H, F.gram (u.val ++ [i]) := by
    rw [F.D_eq,mul_add,add_mul, mul_assoc _ (η • F.e),smul_mul_assoc,F.e_shift,
      smul_zero,mul_zero,add_zero,Finset.mul_sum,Finset.sum_mul]
    simp only [h]
  have hs := split_snoc F.hc F.hH F.gram zero
  rw [F.gram_nil] at hs
  simp only [he]
  exact hs

lemma G_rec (u v : List I) :
    F.G u v = star (F.V u) * F.V v + ∑ i, F.G (i :: u) (i :: v) := by
  unfold G
  conv_lhs => rw [F.D_rec,mul_add,add_mul,F.right_p,Finset.mul_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← F.shift_V, ← F.shift_V i v, star_mul]
  simp only [mul_assoc]

lemma G_lower [DecidableEq I] (u v : List I) (hu : cost c u < H) :
    F.G u v = (if u = v then F.e else 0) + ∑ i, F.G (i :: u) (i :: v) := by
  rw [F.G_rec u v]
  split
  · subst v; rw [F.copy _ hu]
  · rename_i h; rw [F.orth _ _ hu h]

lemma G_top (u v : TopWord c H) : F.G u.val v.val = F.Q u v := by
  rw [F.G_rec,F.Q_apply]
  have h (i : I) : H < cost c (i :: u.val) := by rw [cost_cons, u.property]; exact lt_add_of_pos_left _ (F.hc i)
  simp only [fun i => F.G_past_left (h i) (i :: v.val), Finset.sum_const_zero, add_zero]

end Frame
end SynchronousBinary.Tsirelson.ScalarTrace
