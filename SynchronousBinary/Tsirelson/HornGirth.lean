import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Finite

/-! Finite involutive labels with no short collisions. Each generator
swaps the endpoints of the corresponding edges of the ball of reduced
words. A missing edge at the boundary acts as the identity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn

namespace Girth
variable {I : Type*} {L : ℕ}

def words (I : Type*) (L : ℕ) : Set (List I) :=
  {w | w.length ≤ L ∧ w.IsChain (· ≠ ·)}

lemma finite_words [Finite I] : (words I L).Finite :=
  (List.finite_length_le I L).subset fun _ h => h.1

lemma cons_iff {i : I} {w : List I} : i :: w ∈ words I L ↔
    w ∈ words I L ∧ w.length < L ∧ w.head? ≠ some i := by
  cases w with
  | nil => simp [words,Nat.one_le_iff_ne_zero]
  | cons j t =>
    simp only [words,Set.mem_ofPred_eq,List.length_cons,List.isChain_cons_cons,List.head?_cons,
      ne_eq,Option.some.injEq]
    constructor
    · rintro ⟨h,a,b⟩
      exact ⟨⟨by omega,b⟩,by omega,Ne.symm a⟩
    · rintro ⟨⟨_,h⟩,a,b⟩
      exact ⟨a,Ne.symm b,h⟩

variable [DecidableEq I]

def toggle (L : ℕ) (i : I) (w : List I) : List I :=
  if w.head? = some i then w.tail else if w.length < L then i :: w else w

lemma toggle_cons {i : I} {w : List I} :
    toggle L i (i :: w) = w := by simp [toggle]

lemma toggle_tail {i : I} {w : List I} (h : i :: w ∈ words I L) :
    toggle L i w = i :: w := by
  obtain ⟨_,hl,hn⟩ := cons_iff.mp h
  rw [toggle,if_neg hn,if_pos hl]

lemma toggle_spec (i : I) {w : List I} (h : w ∈ words I L) :
    toggle L i w ∈ words I L ∧ toggle L i (toggle L i w) = w := by
  by_cases e : w.head? = some i
  · cases w with
    | nil => simp at e
    | cons j w =>
      have eq : j = i := Option.some.inj e
      subst j
      rw [toggle_cons]
      exact ⟨(cons_iff.mp h).1,toggle_tail h⟩
  · by_cases hl : w.length < L
    · have hc := cons_iff.mpr ⟨h,hl,e⟩
      rw [toggle_tail hc,toggle_cons]
      exact ⟨hc,rfl⟩
    · simp only [toggle,if_neg e,if_neg hl,h,and_self]

def move (L : ℕ) (i : I) (w : words I L) : words I L :=
  ⟨toggle L i w.val,(toggle_spec i w.property).1⟩

lemma involutive (L : ℕ) (i : I) : Function.Involutive (move L i) :=
  fun w => Subtype.ext (toggle_spec i w.property).2

def label (L : ℕ) (i : I) : Equiv.Perm (words I L) :=
  ⟨move L i,move L i,involutive L i,involutive L i⟩

def root (I : Type*) (L : ℕ) : words I L := ⟨[],by simp [words]⟩

lemma evaluate {w : List I} (h : w ∈ words I L) :
    ((w.map (label L)).prod (root I L)).val = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
    change toggle L i ((w.map (label L)).prod (root I L)).val = _
    rw [ih (cons_iff.mp h).1]
    exact toggle_tail h

end Girth

open Girth in
theorem finite_girth (I : Type) [Fintype I] (L : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (u : I → G),
      (∀ i, u i * u i = 1) ∧ Set.InjOn (fun w : List I => (w.map u).prod)
        {w | w.length ≤ L ∧ w.IsChain (· ≠ ·)} := by
  classical
  let : Fintype (words I L) := finite_words.fintype
  refine ⟨Equiv.Perm (words I L),inferInstance,inferInstance,label L,?_,?_⟩
  · intro i
    exact Equiv.ext (involutive L i)
  · intro w hw v hv h
    have e := congrArg (fun p : Equiv.Perm (words I L) => (p (root I L)).val) h
    exact (evaluate (L:=L) hw).symm.trans (e.trans (evaluate (L:=L) hv))

end SynchronousBinary.Tsirelson.Weighted.Horn

