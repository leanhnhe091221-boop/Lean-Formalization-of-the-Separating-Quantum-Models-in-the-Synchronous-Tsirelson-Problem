import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A dilation argument for arithmetic specialization. Instead of consecutive
integers, test a finite set of multiples all congruent to one modulo the
prescribed modulus. A repeated obstruction at two multiples admits one
more round of differencing. -/
set_option autoImplicit false
noncomputable section

namespace SynchronousBinary.Tsirelson.Word
open Filter Topology

/-- At depth zero the exceptional set is bounded. At each higher depth
intersecting two distinct positive dilates reduces the depth. -/
def Sparse : ℕ → (ℕ → Prop) → Prop
  | 0, P => ∀ᶠ n in atTop, ¬ P n
  | k+1, P => ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b →
      Sparse k (fun n => P (a*n) ∧ P (b*n))

theorem tendsto_dilate {a : ℕ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a * n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id

namespace Sparse

variable {k l : ℕ} {P Q : ℕ → Prop}

theorem subset (h : Sparse k Q) (hp : ∀ n, P n → Q n) : Sparse k P := by
  induction k generalizing P Q with
  | zero => exact Eventually.mono h fun n hn h' => hn (hp n h')
  | succ k ih =>
    intro a b ha hb hab
    exact ih (h a b ha hb hab) fun n hn => ⟨hp _ hn.1, hp _ hn.2⟩

theorem succ (h : Sparse k P) : Sparse (k+1) P := by
  induction k generalizing P with
  | zero =>
    intro a b ha _ _
    exact ((tendsto_dilate ha).eventually h).mono fun _ hn h' => hn h'.1
  | succ k ih =>
    intro a b ha hb hab
    exact ih (h a b ha hb hab)

theorem lift (h : Sparse k P) (hk : k ≤ l) : Sparse l P := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Simultaneous avoidance on every arithmetic progression. -/
theorem avoid {ι : Type*} [Fintype ι] (B : ι → ℕ → Prop)
    (h : ∀ i, Sparse k (B i)) (r m : ℕ) (hm : 0 < m) :
    ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧ ∀ i, ¬ B i n := by
  classical
  induction k generalizing ι with
  | zero =>
    have he : ∀ᶠ n in atTop, ∀ i, ¬ B i n := eventually_all.mpr h
    apply frequently_atTop.mpr
    intro N
    obtain ⟨K,hK⟩ := eventually_atTop.mp he
    have hn : max N K ≤ r + max N K * m :=
      (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left _ _)
    exact ⟨_,(le_max_left _ _).trans hn,⟨max N K,rfl⟩,hK _ ((le_max_right _ _).trans hn)⟩
  | succ k ih =>
    let J := Fin (Fintype.card ι + 1)
    let a : J → ℕ := fun j => 1 + j.val * m
    have ha : ∀ j, 0 < a j := fun j => by unfold a; omega
    have hinj : Function.Injective a := by
      intro i j h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel h))
    let T := ι × {p : J × J // p.1 ≠ p.2}
    let E (t : T) (n : ℕ) := B t.1 (a t.2.val.1 * n) ∧ B t.1 (a t.2.val.2 * n)
    have hE (t : T) : Sparse k (E t) :=
      h _ _ _ (ha _) (ha _) (hinj.ne t.2.property)
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,hn,⟨l,hl⟩,hne⟩ := frequently_atTop.mp (ih E hE) N
    have hav : ∃ j : J, ∀ i, ¬ B i (a j * n) := by
      by_contra! hh
      choose f hf using hh
      obtain ⟨x,y,hxy,hf'⟩ := Fintype.exists_ne_map_eq_of_card_lt f
        (by simp [J])
      exact hne (f x,⟨(x,y),hxy⟩) ⟨hf x,hf'.symm ▸ hf y⟩
    obtain ⟨j,hj⟩ := hav
    refine ⟨a j * n, hn.trans (Nat.le_mul_of_pos_left _ (ha j)), ⟨l + j.val * n,?_⟩,hj⟩
    unfold a
    rw [hl]
    ring

theorem avoid_finite {ι : Type*} [Fintype ι] (B : ι → ℕ → Prop)
    (h : ∀ i, ∃ k, Sparse k (B i)) (r m : ℕ) (hm : 0 < m) :
    ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧ ∀ i, ¬ B i n := by
  choose k hk using h
  exact avoid (k := Finset.univ.sup k) B
    (fun i => (hk i).lift (Finset.le_sup (f := k) (Finset.mem_univ i))) r m hm

end Sparse

end SynchronousBinary.Tsirelson.Word
