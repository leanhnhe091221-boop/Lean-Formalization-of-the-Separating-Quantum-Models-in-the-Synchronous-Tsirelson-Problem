import SynchronousBinary.Eight.Words.IntervalWordLength
import SynchronousBinary.Eight.Words.BinaryWordIsolation
import Mathlib.Data.List.Rotate

/-! Internal positions in the constructed intervals have nonmarker heads.
Every noninitial cyclic reading is either internal or starts with the suffix
reserved for intervals other than the first. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord

lemma period_isolated (l : ℕ) (hl : 2≤l) : Isolated (period l) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
  simpa [period,Nat.add_comm,List.replicate_succ] using
    Isolated.oneZero (Isolated.replicate_false n)

lemma body_isolated (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (hS : ∀ l∈S, 2≤l) :
    Isolated (body S p R) := by
  apply Isolated.flatMap
  intro l hl
  exact (period_isolated l (hS l (by simpa using hl))).replicate_flatten _

lemma suffix_isolated (first : Bool) : Isolated (suffix first) := by
  cases first
  · exact .zero (.zero (.oneZero .nil))
  · exact .zero (.oneZero .nil)

lemma interval_head_tail (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool) :
    interval S p R first=true::(interval S p R first).tail := by
  rfl

lemma interval_tail_isolated (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool)
    (hS : ∀ l∈S, 2≤l) : Isolated (interval S p R first).tail := by
  simp only [interval,markerPrefix,List.append_assoc,List.cons_append,List.nil_append,List.tail_cons]
  exact .oneZero (((Isolated.oneZero (Isolated.zero Isolated.nil)).replicate_flatten R).append
    ((suffix_isolated first).append (body_isolated S p R hS)))

lemma interval_interior (S : Finset ℕ) (p : ℕ → ℝ) (R : ℕ) (first : Bool)
    (hS : ∀ l∈S, 2≤l) (i : ℕ) (hi : 0 < i) (hi' : i<(interval S p R first).length)
    (t : List Bool) : NonmarkerHead ((interval S p R first).drop i++t) := by
  cases i with
  | zero => omega
  | succ i =>
    have hlen := congrArg List.length (interval_head_tail S p R first)
    simp only [List.length_cons] at hlen
    exact (interval_tail_isolated S p R first hS).drop_append i (by omega) t

def NonfirstHead (R : ℕ) (w : List Bool) : Prop :=
  ∃ t, w=(markerPrefix R++suffix false)++t

lemma NonfirstHead.append {R : ℕ} {w : List Bool} (hw : NonfirstHead R w) (t : List Bool) :
    NonfirstHead R (w++t) := by
  obtain ⟨u,rfl⟩ := hw
  exact ⟨u++t,by simp only [List.append_assoc]⟩

lemma nonfirst_drop (S : Finset ℕ) (R : ℕ) (hS : ∀ l∈S, 2≤l)
    (L : List (ℕ → ℝ)) (i : ℕ)
    (hi : i<(L.flatMap (fun p => interval S p R false)).length) :
    NonfirstHead R ((L.flatMap (fun p => interval S p R false)).drop i) ∨
      NonmarkerHead ((L.flatMap (fun p => interval S p R false)).drop i) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p L ih =>
    by_cases hi' : i<(interval S p R false).length
    · rw [List.flatMap_cons,List.drop_append_of_le_length hi'.le]
      by_cases hi0 : i=0
      · subst i
        exact Or.inl ⟨body S p R++L.flatMap (fun p => interval S p R false),
          by simp [interval,List.append_assoc]⟩
      · exact Or.inr (interval_interior S p R false hS i (by omega) hi' _)
    · rw [List.flatMap_cons,List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_of_not_gt hi'),List.nil_append]
      apply ih
      simp only [List.flatMap_cons,List.length_append] at hi
      omega

lemma word_succ (m : ℕ) (S : Finset ℕ) (p : Fin (m+1) → ℕ → ℝ) (R : ℕ) :
    word (m+1) S p R=interval S (p 0) R true++
      (List.ofFn (fun j : Fin m => p j.succ)).flatMap (fun q => interval S q R false) := by
  simp [word,List.ofFn_succ,List.flatMap_def,List.map_ofFn,Function.comp_def]

theorem noninitial_rotation_head (m : ℕ) (S : Finset ℕ) (p : Fin (m+1) → ℕ → ℝ)
    (R : ℕ) (hS : ∀ l∈S, 2≤l) (i : ℕ) (hi : 0 < i) (hi' : i<(word (m+1) S p R).length) :
    NonfirstHead R ((word (m+1) S p R).rotate i) ∨
      NonmarkerHead ((word (m+1) S p R).rotate i) := by
  rw [List.rotate_eq_drop_append_take hi'.le]
  have hd : NonfirstHead R ((word (m+1) S p R).drop i) ∨
      NonmarkerHead ((word (m+1) S p R).drop i) := by
    rw [word_succ]
    by_cases hiI : i<(interval S (p 0) R true).length
    · rw [List.drop_append_of_le_length hiI.le]
      exact Or.inr (interval_interior S (p 0) R true hS i hi hiI _)
    · rw [List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_gt hiI),List.nil_append]
      apply nonfirst_drop S R hS
      rw [word_succ,List.length_append] at hi'
      omega
  rcases hd with hd|hd
  · exact Or.inl (hd.append _)
  · exact Or.inr (hd.append _)

end SynchronousBinary.IntervalWord
