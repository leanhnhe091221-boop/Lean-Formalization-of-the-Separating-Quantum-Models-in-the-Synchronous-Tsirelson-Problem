import SynchronousBinary.Tsirelson.ScalarTraceFlag

/-! ## The finite tree and its two decompositions -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

variable {A B I : Type*} {c : I → ℝ} {H : ℝ}
abbrev TopWord (c : I → ℝ) (H : ℝ) := {w : List I // cost c w = H}
abbrev Node (c : I → ℝ) (H : ℝ) := Lower c H ⊕ TopWord c H

def letters : Node c H → List I := Sum.elim Subtype.val Subtype.val

lemma letters_injective : Function.Injective (letters (c:=c) (H:=H)) := by
  rintro (u|u) (v|v) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (u.property.ne (congrArg (cost c) h |>.trans v.property)).elim
  · exact (v.property.ne (congrArg (cost c) h.symm |>.trans u.property)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

lemma node_cost (j : Node c H) : cost c (letters j) ≤ H := by
  cases j with
  | inl u => exact u.property.le
  | inr u => exact u.property.le

lemma node_of_cost {w : List I} (h : cost c w ≤ H) :
    ∃ j : Node c H, letters j = w := by
  rcases lt_or_eq_of_le h with lt|eq
  · exact ⟨Sum.inl ⟨w,lt⟩,rfl⟩
  · exact ⟨Sum.inr ⟨w,eq⟩,rfl⟩

@[simp] lemma cost_nil (c : I → ℝ) : cost c [] = 0 := rfl

@[simp] lemma cost_append (c : I → ℝ) (u v : List I) :
    cost c (u ++ v) = cost c u + cost c v := by simp [cost]

@[simp] lemma cost_reverse (c : I → ℝ) (u : List I) :
    cost c u.reverse = cost c u := by simp [cost]

lemma cost_zero_iff (hc : ∀ i, 0 < c i) (u : List I) : cost c u = 0 ↔ u = [] := by
  cases u with
  | nil => simp
  | cons i l =>
    have h := add_pos_of_pos_of_nonneg (hc i) (cost_nonneg c hc l)
    simp [cost_cons, h.ne']

def branch : Option (I × Lower c H) → List I
  | none => []
  | some (i,u) => i :: u.val

lemma branch_injective : Function.Injective (branch (c:=c) (H:=H)) := by
  rintro (_|⟨i,u⟩) (_|⟨j,v⟩) h
  · rfl
  · cases h
  · cases h
  · have hs := List.cons.inj h
    exact congrArg some (Prod.ext hs.1 (Subtype.ext hs.2))

variable [Fintype I] [Fintype (Lower c H)] [Fintype (TopWord c H)]

lemma finite_top_words (hc : ∀ i, 0 < c i) (H : ℝ) : Finite (TopWord c H) := by
  have h : {l : List I | cost c l = H}.Finite := by
    apply (finite_lower_words c hc (H+1)).subset
    intro l hl
    change cost c l = H at hl
    change cost c l < H+1
    linarith
  exact h

theorem split_cons [AddCommMonoid B] (hc : ∀ i, 0 < c i) (hH : 0 < H)
    (f : List I → B) (hz : ∀ l, H < cost c l → f l = 0) :
    (∑ u : Lower c H, f u.val) + (∑ t : TopWord c H, f t.val) =
    f [] + ∑ i, ∑ u : Lower c H, f (i :: u.val) := by
  have exist (j : Node c H) : ∃ b : Option (I × Lower c H), branch b = letters j := by
    have h := node_cost j
    cases he : letters j with
    | nil => exact ⟨none,rfl⟩
    | cons i l =>
      rw [he, cost_cons] at h
      exact ⟨some (i,⟨l,by linarith [hc i]⟩),rfl⟩
  choose φ hφ using exist
  have inj : Function.Injective φ := fun u v h =>
    letters_injective ((hφ u).symm.trans ((congrArg branch h).trans (hφ v)))
  have z (b) (hb : b ∉ Set.range φ) : f (branch b) = 0 := by
    apply hz
    by_contra! le
    obtain ⟨j, hj⟩ := node_of_cost le
    exact hb ⟨j, branch_injective ((hφ j).trans hj)⟩
  have h := Fintype.sum_of_injective φ inj (fun j => f (letters j)) (fun b => f (branch b))
    z (fun j => congrArg f (hφ j).symm)
  simpa only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type,
    letters, Sum.elim_inl, Sum.elim_inr, branch] using h

omit [Fintype I] in
lemma reverse_sum {p : List I → Prop} [Fintype {w // p w}] [AddCommMonoid B]
    (stable : ∀ w, p w → p w.reverse) (f : List I → B) :
    (∑ u : {w // p w}, f u.val.reverse) = ∑ u : {w // p w}, f u.val := by
  let e : Equiv.Perm {w // p w} :=
    ⟨fun u => ⟨u.val.reverse, stable u.val u.property⟩,
     fun u => ⟨u.val.reverse, stable u.val u.property⟩,
     fun u => Subtype.ext (List.reverse_reverse _), fun u => Subtype.ext (List.reverse_reverse _)⟩
  exact Equiv.sum_comp e (fun u => f u.val)

theorem split_snoc [AddCommMonoid B] (hc : ∀ i, 0 < c i) (hH : 0 < H)
    (f : List I → B) (hz : ∀ l, H < cost c l → f l = 0) :
    (∑ u : Lower c H, f u.val) + (∑ t : TopWord c H, f t.val) =
    f [] + ∑ i, ∑ u : Lower c H, f (u.val ++ [i]) := by
  have lo := fun w (h : cost c w < H) => show cost c w.reverse < H by simpa using h
  have hi := fun w (h : cost c w = H) => show cost c w.reverse = H by simpa using h
  have h := split_cons hc hH (fun w => f w.reverse)
    (fun l hl => hz _ (by simpa using hl))
  rw [reverse_sum (p:=fun w => cost c w < H) lo f,
    reverse_sum (p:=fun w => cost c w = H) hi f] at h
  rw [h, List.reverse_nil]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [List.reverse_cons] using
    reverse_sum (p:=fun w => cost c w < H) lo (fun w => f (w ++ [i]))

end SynchronousBinary.Tsirelson.ScalarTrace
