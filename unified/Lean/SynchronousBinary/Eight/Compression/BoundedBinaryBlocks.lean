import SynchronousBinary.Eight.Compression.BinaryFractionBounds
import Mathlib.Data.List.Rotate

/-! A cycle made from bounded-length blocks starting in 1 sees a 1 within a
uniform number of digits from every position. -/
namespace SynchronousBinary.BinaryWord

lemma true_mem_take_after_prefix (a b : List Bool) (D : ℕ) (ha : a.length<D) :
    true∈(a++true::b).take D := by
  apply List.mem_take_iff_getElem.mpr
  refine ⟨a.length,by simp; omega,?_⟩
  simp

lemma blocks_append_starts_one (L : List (List Bool))
    (hL : ∀ w∈L, ∃ a, w=true::a) (t : List Bool) (ht : ∃ a, t=true::a) :
    ∃ a, L.flatten++t=true::a := by
  cases L with
  | nil => simpa using ht
  | cons w L =>
    obtain ⟨a,rfl⟩ := hL w (by simp)
    exact ⟨a++L.flatten++t,by simp⟩

theorem bounded_blocks_drop (D : ℕ) (hD : 0<D) (L : List (List Bool))
    (hL : ∀ w∈L, (∃ a, w=true::a) ∧ w.length≤D)
    (t : List Bool) (ht : ∃ a, t=true::a) (i : ℕ) (hi : i<L.flatten.length) :
    true∈(L.flatten.drop i++t).take D := by
  induction L generalizing i with
  | nil => simp at hi
  | cons w L ih =>
    obtain ⟨⟨a,ha⟩,hlen⟩ := hL w (by simp)
    have hrest : ∀ w∈L, (∃ a, w=true::a) ∧ w.length≤D := fun w hw => hL w (by simp [hw])
    by_cases hiw : i<w.length
    · rw [List.flatten_cons,List.drop_append_of_le_length hiw.le,List.append_assoc]
      by_cases hi0 : i=0
      · subst i
        rw [List.drop_zero,ha]
        simpa using true_mem_take_after_prefix [] (a++(L.flatten++t)) D hD
      · obtain ⟨b,hb⟩ := blocks_append_starts_one L (fun w hw => (hrest w hw).1) t ht
        rw [hb]
        exact true_mem_take_after_prefix (w.drop i) b D (by simp only [List.length_drop]; omega)
    · rw [List.flatten_cons,List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_gt hiw),
        List.nil_append]
      apply ih hrest
      simp only [List.flatten_cons,List.length_append] at hi
      omega

theorem bounded_blocks_rotate (D : ℕ) (hD : 0<D) (L : List (List Bool))
    (hL : ∀ w∈L, (∃ a, w=true::a) ∧ w.length≤D) (i : ℕ) (hi : i<L.flatten.length) :
    true∈(L.flatten.rotate i).take D := by
  have hfirst : ∃ a, L.flatten=true::a := by
    cases L with
    | nil => simp at hi
    | cons w L =>
      obtain ⟨a,rfl⟩ := (hL w (by simp)).1
      exact ⟨a++L.flatten,rfl⟩
  by_cases hi0 : i=0
  · subst i
    obtain ⟨a,ha⟩ := hfirst
    rw [List.rotate_zero,ha]
    simpa using true_mem_take_after_prefix [] a D hD
  · rw [List.rotate_eq_drop_append_take hi.le]
    apply bounded_blocks_drop D hD L hL _ ?_ i hi
    obtain ⟨a,ha⟩ := hfirst
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    exact ⟨a.take n,by simp [ha]⟩

theorem periodicFraction_lower_of_true_mem_take (w : List Bool) (D : ℕ)
    (hw : true∈w.take D) : 1/(2:ℝ)^D≤periodicFraction w := by
  have hn : 1≤numeral (w.take D) := numeral_pos _ hw
  have hnR : (1:ℝ)≤numeral (w.take D) := by exact_mod_cast hn
  have hlen : (w.take D).length≤D := by simp
  have hpow : (2:ℝ)^(w.take D).length≤2^D :=
    pow_le_pow_right₀ (by norm_num) hlen
  have hp : prefixValue (w.take D)≤periodicFraction w := by
    have hpos : 0<w.length := List.length_pos_iff.mpr (by
      intro he
      simp [he] at hw)
    simpa only [List.take_append_drop] using
      (periodicFraction_prefix_bounds (w.take D) (w.drop D) (by simpa using hpos)).1
  apply le_trans _ hp
  unfold prefixValue
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [pow_pos (by norm_num : (0:ℝ)<2) D]

end SynchronousBinary.BinaryWord
