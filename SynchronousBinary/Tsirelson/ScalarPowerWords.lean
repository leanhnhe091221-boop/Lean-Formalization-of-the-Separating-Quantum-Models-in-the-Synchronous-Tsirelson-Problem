import SynchronousBinary.Tsirelson.ScalarGram
import SynchronousBinary.Tsirelson.ScalarTracePaths

/-! ## Counting completions of a pure-power prefix -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
namespace Pure
open Finset
variable {A I : Type*} {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)] [DecidableEq I]

variable [Ring A] [StarRing A] [Algebra ℝ A]
variable (F : Frame c H η A) (p : I → ℕ)
  (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
  (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)


def powerColumn (F : Frame c H η A) (p : I → ℕ) (i : I) :=
  if p i = 0 then 0 else star (F.V (List.replicate (p i) i))

def below (c : I → ℝ) (H : ℝ) [Fintype (Lower c H)] (i : I) (u : Lower c H) : ℝ :=
  ∑ w : Lower c H, if cost c (w.val ++ i :: u.val) < H then 1 else 0

omit [DecidableEq I] [Fintype (Lower c H)] [Fintype (TopWord c H)] in
lemma power_at (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)
    (w : List I) (h : cost c w = H) (i : I) (hi : i ∈ w) :
    w = List.replicate (p i) i ∧ p i ≠ 0 := by
  obtain ⟨j,hj⟩ := only w h
  rw [hj] at hi
  obtain ⟨nz,rfl⟩ := List.mem_replicate.mp hi
  exact ⟨hj,nz⟩

omit [Fintype (Lower c H)] [Fintype (TopWord c H)] in
lemma completion_iff (hc : ∀ i, 0 < c i)
    (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
    (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)
    (i : I) (u : Lower c H) :
    u ∈ prefixes c hc H p top i ↔ ∃ w : Lower c H, cost c (w.val ++ i :: u.val) = H := by
  constructor
  · intro h
    obtain ⟨n,_,rfl⟩ := mem_image.mp h
    let m := p i - (n.val + 1)
    have hlt : m < p i := by unfold m; omega
    let w := prefixWord c hc H p top i ⟨m,hlt⟩
    exact ⟨w,by
      change cost c (List.replicate m i ++ i :: List.replicate n.val i) = H
      rw [← List.replicate_succ,List.replicate_append_replicate,
        show m + (n.val + 1) = p i by unfold m; omega,cost_power,top _ (by omega)]⟩
  · rintro ⟨w,hw⟩
    have he := (power_at p only _ hw i (by simp)).1
    have len := congrArg List.length he
    simp only [List.length_append,List.length_cons,List.length_replicate] at len
    refine mem_image.mpr ⟨⟨u.val.length,by omega⟩,mem_univ _,Subtype.ext ?_⟩
    symm
    apply List.eq_replicate_length.mpr
    intro j hj
    have h : j ∈ w.val ++ i::u.val := List.mem_append.mpr (Or.inr (List.mem_cons_of_mem i hj))
    rw [he] at h
    exact List.eq_of_mem_replicate h

include top only in
lemma completion_count (hc : ∀ i, 0 < c i) (i : I) (u : Lower c H) :
    (∑ w : Lower c H, if cost c (w.val ++ i :: u.val) = H then (1:ℝ) else 0) =
    onPath (prefixes c hc H p top) i u := by
  rw [onPath]
  by_cases h : u ∈ prefixes c hc H p top i
  · rw [if_pos h]
    obtain ⟨w,hw⟩ := (completion_iff p hc top only i u).mp h
    rw [sum_eq_single w,if_pos hw]
    · intro v _ ne
      refine if_neg fun hv => ne (Subtype.ext (List.append_cancel_right (bs:=i :: u.val) ?_))
      exact (power_at p only _ hv i (by simp)).1.trans (power_at p only _ hw i (by simp)).1.symm
    · exact fun h => (h (mem_univ _)).elim
  · rw [if_neg h]
    exact sum_eq_zero fun w _ => if_neg fun hw => h ((completion_iff p hc top only i u).mpr ⟨w,hw⟩)

omit [DecidableEq I] in
lemma G_positive (i j : I) (u v : List I) :
    F.G (i::u) (j::v) =
      ∑ w : Lower c H, star (F.V (w.val ++ i::u)) * F.V (w.val ++ j::v) := by
  rw [F.G_expand,add_eq_left]
  refine sum_eq_zero fun t _ => ?_
  have h : H < cost c (t.val ++ j :: v) := by
    rw [cost_append,t.property,cost_cons]
    exact lt_add_of_pos_right _ (add_pos_of_pos_of_nonneg (F.hc j) (cost_nonneg _ F.hc v))
  rw [F.past _ h,mul_zero]

include top only in
lemma G_diagonal (i : I) (u : Lower c H) :
    F.G (i::u.val) (i::u.val) = below c H i u • F.e +
      onPath (prefixes c F.hc H p top) i u • X (powerColumn F p) i := by
  rw [G_positive,below,← completion_count p top only,Finset.sum_smul,Finset.sum_smul,
    ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rcases lt_trichotomy (cost c (w.val ++ i :: u.val)) H with h|h|h
  · rw [if_pos h,if_neg h.ne,one_smul,zero_smul,add_zero,F.copy _ h]
  · obtain ⟨he,nz⟩ := power_at p only _ h i (by simp)
    rw [if_neg (not_lt.mpr h.ge),if_pos h,zero_smul,one_smul,zero_add,
      X,powerColumn,if_neg nz,star_star,he]
  · rw [if_neg (not_lt.mpr h.le),if_neg h.ne',zero_smul,zero_smul,
      F.past _ h,mul_zero,add_zero]

omit [DecidableEq I] in
lemma only_top (u v : List I) (ne : u ≠ v) (h : star (F.V u) * F.V v ≠ 0) :
    cost c u = H ∧ cost c v = H := by
  have eq : cost c u = cost c v := by
    by_contra hn
    exact h (F.diff_cost _ _ hn)
  suffices a : cost c u = H from ⟨a,eq.symm.trans a⟩
  rcases lt_trichotomy (cost c u) H with a|a|a
  · exact (h (F.orth _ _ a ne)).elim
  · exact a
  · exact (h (by rw [F.past _ a,star_zero,zero_mul])).elim

omit [DecidableEq I] in
include only in
lemma G_lateral (i : I) (u v : Lower c H) (ne : u ≠ v) :
    F.G (i :: u.val) (i :: v.val) = 0 := by
  rw [G_positive]
  refine sum_eq_zero fun w _ => ?_
  by_contra h
  have n : w.val ++ i::u.val ≠ w.val ++ i::v.val :=
    fun e => ne (Subtype.ext (List.cons.inj (List.append_cancel_left e)).2)
  obtain ⟨a,b⟩ := only_top F _ _ n h
  exact n ((power_at p only _ a i (by simp)).1.trans (power_at p only _ b i (by simp)).1.symm)

include only in
lemma G_distinct (i j : I) (ne : i ≠ j) (u v : Lower c H) :
    F.G (i :: u.val) (j :: v.val) =
      if cost c (i::u.val) = H ∧ cost c (j::v.val) = H then blocks (powerColumn F p) i j
      else 0 := by
  let root : Lower c H := ⟨[],F.hH⟩
  rw [G_positive,sum_eq_single root]
  · change star (F.V (i :: u.val)) * F.V (j :: v.val) = _
    split_ifs with h
    · obtain ⟨a,hi⟩ := power_at p only _ h.1 i (by simp)
      obtain ⟨b,hj⟩ := power_at p only _ h.2 j (by simp)
      rw [a,b,blocks,powerColumn,powerColumn,if_neg hi,if_neg hj,star_star]
    · by_contra nz
      exact h (only_top F _ _ (fun e => ne (List.cons.inj e).1) nz)
  · intro w _ nw
    by_contra nz
    have n : w.val ++ i::u.val ≠ w.val ++ j::v.val :=
      fun e => ne (List.cons.inj (List.append_cancel_left e)).1
    obtain ⟨ha,hb⟩ := only_top F _ _ n nz
    have a := (power_at p only _ ha i (by simp)).1
    have b := (power_at p only _ hb j (by simp)).1
    have hn : w.val ≠ [] := fun e => nw (Subtype.ext e)
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil w.val hn
    have ki : k ∈ w.val ++ i :: u.val := List.mem_append.mpr (Or.inl hk)
    have kj : k ∈ w.val ++ j :: v.val := List.mem_append.mpr (Or.inl hk)
    rw [a] at ki
    rw [b] at kj
    exact ne ((List.eq_of_mem_replicate ki).symm.trans (List.eq_of_mem_replicate kj))
  · exact fun h => (h (mem_univ _)).elim

omit [DecidableEq I] [Fintype (TopWord c H)] in
include top only in
lemma sum_last (hc : ∀ i, 0 < c i) (i : I) (a : ℝ) :
    (∑ u : Lower c H, if cost c (i :: u.val) = H then a else 0) =
      if p i = 0 then 0 else a := by
  by_cases h : p i = 0
  · rw [if_pos h]
    exact sum_eq_zero fun u _ => if_neg fun eq => (power_at p only _ eq i (by simp)).2 h
  let u := prefixWord c hc H p top i ⟨p i - 1,by omega⟩
  have hu : cost c (i :: u.val) = H := by
    change cost c (i :: List.replicate (p i - 1) i) = _
    rw [← List.replicate_succ,show p i - 1 + 1 = p i by omega,cost_power,top _ h]
  rw [if_neg h,sum_eq_single u,if_pos hu]
  · intro v _ ne
    refine if_neg fun hv => ne (Subtype.ext (List.cons.inj ((power_at p only _ hv i (by simp)).1.trans (power_at p only _ hu i (by simp)).1.symm)).2)
  · exact fun h => (h (mem_univ _)).elim
end Pure
end SynchronousBinary.Tsirelson.ScalarTrace
