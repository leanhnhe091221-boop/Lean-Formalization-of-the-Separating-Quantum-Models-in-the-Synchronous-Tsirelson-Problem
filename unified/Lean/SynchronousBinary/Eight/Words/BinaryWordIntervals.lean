import SynchronousBinary.Eight.Words.BinaryWordIsolation
import Mathlib.Data.List.Rotate

/-! Positions in a concatenation of marked intervals. The initial positions
are the lengths of the flattened prefixes; all other cyclic readings start
inside an isolated tail. -/
namespace SynchronousBinary.BinaryWord

lemma flatten_split_at (L : List (List Bool)) (j : Fin L.length) :
    L.flatten=(L.take j.val).flatten++(L.get j++(L.drop (j.val+1)).flatten) := by
  calc
    L.flatten=((L.take j.val)++L.drop j.val).flatten :=
      congrArg List.flatten (List.take_append_drop j.val L).symm
    _ = _ := by rw [List.flatten_append,List.drop_eq_getElem_cons j.isLt,List.flatten_cons]; rfl

lemma flatten_start_lt (L : List (List Bool)) (j : Fin L.length) (hj : 0<(L.get j).length) :
    (L.take j.val).flatten.length<L.flatten.length := by
  have he := congrArg List.length (flatten_split_at L j)
  simp only [List.length_append] at he
  omega

lemma flatten_rotation_at (L : List (List Bool)) (j : Fin L.length) :
    ∃ t, L.flatten.rotate (L.take j.val).flatten.length=L.get j++t := by
  refine ⟨(L.drop (j.val+1)).flatten++(L.take j.val).flatten,?_⟩
  rw [flatten_split_at L j,List.rotate_append_length_eq,List.append_assoc]

theorem flatten_drop_noninitial (L : List (List Bool))
    (hL : ∀ w∈L, w=true::w.tail ∧ Isolated w.tail) (i : ℕ) (hi : i<L.flatten.length)
    (hs : ∀ j : Fin L.length, i≠(L.take j.val).flatten.length) :
    NonmarkerHead (L.flatten.drop i) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons w L ih =>
    obtain ⟨hw,hwI⟩ := hL w (by simp)
    have hi0 : i≠0 := by simpa using hs ⟨0,by simp⟩
    by_cases hiw : i<w.length
    · rw [List.flatten_cons,List.drop_append_of_le_length hiw.le]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hlen := congrArg List.length hw
      simp only [List.length_cons] at hlen
      rw [hw]
      exact hwI.drop_append n (by omega) L.flatten
    · rw [List.flatten_cons,List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_gt hiw),
        List.nil_append]
      apply ih (fun a ha => hL a (by simp [ha]))
      · simp only [List.flatten_cons,List.length_append] at hi
        omega
      · intro j he
        have hs' := hs ⟨j.val+1,by simp⟩
        simp only [List.take_succ_cons,List.flatten_cons,List.length_append] at hs'
        omega

theorem flatten_rotation_noninitial (L : List (List Bool))
    (hL : ∀ w∈L, w=true::w.tail ∧ Isolated w.tail) (i : ℕ) (hi : i<L.flatten.length)
    (hs : ∀ j : Fin L.length, i≠(L.take j.val).flatten.length) :
    NonmarkerHead (L.flatten.rotate i) := by
  rw [List.rotate_eq_drop_append_take hi.le]
  exact (flatten_drop_noninitial L hL i hi hs).append _

end SynchronousBinary.BinaryWord
