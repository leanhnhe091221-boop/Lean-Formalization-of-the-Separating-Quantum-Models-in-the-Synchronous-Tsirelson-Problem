import SynchronousBinary.Tsirelson.ScalarNormalize

/-! ## Two telescoping identities on the cost tree -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]

variable [Fintype I]

omit [PartialOrder A] [StarOrderedRing A] in
lemma telescope (f g : List I → A) (child : I → List I → List I)
    (split : (∑ u : Lower c H, f u.val) + (∑ t : TopWord c H, f t.val) =
      f [] + ∑ i, ∑ u : Lower c H, f (child i u.val))
    (rec : ∀ w, g w = f w - ∑ i, f (child i w))
    (past : ∀ i (t : TopWord c H), f (child i t.val) = 0) :
    (∑ u : Lower c H, g u.val) + (∑ t : TopWord c H, g t.val) = f [] := by
  have tp (t : TopWord c H) : g t.val = f t.val := by
    rw [rec,Finset.sum_eq_zero fun i _ => past i t,sub_zero]
  simp only [tp]
  simp only [rec,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun u : Lower c H => fun i => f (child i u.val)),
    sub_add_eq_add_sub,split,add_sub_cancel_right]

variable (S : I → A) (hc : ∀ i, 0 < c i) (hH : 0 < H)
  (past : ∀ w, H < cost c w → walk S 1 w = 0)
include hc hH past

omit [PartialOrder A] [StarOrderedRing A] in
lemma telescope_D (D : A) (h : D = 1 + ∑ i, star (S i) * D * S i) :
    (∑ u : Lower c H, star (walk S 1 u.val)*walk S 1 u.val) +
    (∑ t : TopWord c H, star (walk S 1 t.val)*walk S 1 t.val) = D := by
  let f := fun w => star (walk S 1 w)*D*walk S 1 w
  have hz : ∀ w, H < cost c w → f w = 0 := by
    intro w h
    simp [f,past w h]
  have root : f [] = D := by simp [f,walk]
  refine Eq.trans ?_ root
  apply telescope (c:=c) (H:=H) f (fun w => star (walk S 1 w)*walk S 1 w)
    List.cons (split_cons hc hH f hz)
  · intro w
    apply eq_sub_iff_add_eq.mpr
    change _ = star (walk S 1 w)*D*walk S 1 w
    conv_rhs => rw [h]
    simp only [f,walk,mul_add,mul_one,add_mul,Finset.mul_sum,Finset.sum_mul,star_mul,mul_assoc]
  · intro i t
    apply hz
    rw [cost_cons,t.property]
    exact lt_add_of_pos_left _ (hc i)

omit [PartialOrder A] [StarOrderedRing A] in
lemma telescope_row {E : A} (e : IsStarProjection E) (h : (∑ i, S i * star (S i)) = 1 - E) :
    let V := fun w => walk S 1 w * E
    (∑ u : Lower c H, V u.val*star (V u.val)) +
      (∑ t : TopWord c H, V t.val*star (V t.val)) = 1 := by
  intro V
  let f := fun w => walk S 1 w * star (walk S 1 w)
  have hz : ∀ w, H < cost c w → f w = 0 := by
    intro w h
    simp [f,past w h]
  have root : f [] = 1 := by simp [f,walk]
  refine Eq.trans ?_ root
  apply telescope (c:=c) (H:=H) f (fun w => V w * star (V w))
    (fun i u => u ++ [i]) (split_snoc hc hH f hz)
  · intro w
    have z : E = 1 - ∑ i, S i * star (S i) := by rw [h,sub_sub_cancel]
    calc
      _ = walk S 1 w * E * star (walk S 1 w) := by
        dsimp only [V]
        rw [star_mul,e.isSelfAdjoint.star_eq,← mul_assoc,
          mul_assoc _ E E,e.isIdempotentElem.eq]
      _ = _ := by
        rw [z]
        simp only [f,walk_snoc S 1 (fun _ => mul_one _) (fun _ => one_mul _),
          star_mul,mul_sub,mul_one,sub_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  · intro i t
    apply hz
    rw [cost_append,t.property,cost_cons,cost_nil,add_zero]
    exact lt_add_of_pos_right _ (hc i)

end SynchronousBinary.Tsirelson.ScalarTrace
