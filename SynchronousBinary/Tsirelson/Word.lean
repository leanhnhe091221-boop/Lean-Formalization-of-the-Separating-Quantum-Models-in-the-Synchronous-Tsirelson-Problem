import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pure powers (§§8.2, 9.3, 10.1) and the distinguished-letter words (§10.2). -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset

variable {ι : Type*}

def cost (f : ι → ℝ) (w : List ι) : ℝ := (w.map f).sum

@[simp] theorem cost_cons (f : ι → ℝ) (i : ι) (w : List ι) :
    cost f (i :: w) = f i + cost f w := by simp [cost]

@[simp] theorem cost_append (f : ι → ℝ) (v w : List ι) :
    cost f (v ++ w) = cost f v + cost f w := by simp [cost]

@[simp] theorem cost_replicate (f : ι → ℝ) (n : ℕ) (i : ι) :
    cost f (List.replicate n i) = n * f i := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [List.replicate_succ, cost_cons, ih, Nat.cast_succ]; ring

section Pure
variable [Fintype ι] [DecidableEq ι]

theorem cost_counts (f : ι → ℝ) (w : List ι) :
    cost f w = ∑ i, (w.count i : ℝ) * f i := by
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    simp only [cost_cons, ih, List.count_cons, beq_iff_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    simp [ite_mul, add_comm]

def other (p : ι → ℕ) (i : ι) := ∏ j ∈ univ.erase i, p j

theorem clear_denominators (p m : ι → ℕ) (hp : ∀ i, 0 < p i) :
    (∑ i, (m i : ℝ) / p i) * ((∏ i, p i : ℕ) : ℝ) =
      ((∑ i, m i * other p i : ℕ) : ℝ) := by
  rw [Finset.sum_mul, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
  rw [← univ.prod_erase_mul p (mem_univ i)]
  simp only [Nat.cast_mul, other]
  field_simp

/-- Isolating one residue in the cleared equation gives divisibility
of each multiplicity by its length. -/
theorem length_dvd_count (p m : ι → ℕ) (hp : ∀ i, 0 < p i)
    (hc : Pairwise fun i j => (p i).Coprime (p j))
    (h : (∑ i, (m i : ℝ) / p i) = 1) (i : ι) : p i ∣ m i := by
  have he : (∑ j, m j * other p j) = ∏ j, p j := by
    have hh := clear_denominators p m hp
    rw [h, one_mul] at hh
    exact_mod_cast hh.symm
  have ho : (p i).Coprime (other p i) :=
    Nat.Coprime.prod_right fun j hj => hc (mem_erase.mp hj).1.symm
  apply ho.dvd_of_dvd_mul_right
  have ha : p i ∣ ∑ j ∈ univ.erase i, m j * other p j := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p
      (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_univ i⟩)) _
  apply (Nat.dvd_add_right ha).mp
  rw [Finset.sum_erase_add _ _ (mem_univ i), he]
  exact Finset.dvd_prod_of_mem p (mem_univ i)

/-- A nonnegative solution consists of one pure power. -/
theorem pure_counts (p m : ι → ℕ) (hp : ∀ i, 0 < p i)
    (hc : Pairwise fun i j => (p i).Coprime (p j))
    (h : (∑ i, (m i : ℝ) / p i) = 1) :
    ∃ i, m i = p i ∧ ∀ j, j ≠ i → m j = 0 := by
  have hd := length_dvd_count p m hp hc h
  choose k hk using hd
  have hsum : (∑ i, k i) = 1 := by
    have h' : (∑ i, (k i : ℝ)) = 1 := by
      refine Eq.trans (sum_congr rfl ?_) h
      intro i _
      have hi : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
      rw [hk, Nat.cast_mul]
      field_simp
    exact_mod_cast h'
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! hs
    simp [hs] at hsum
  have he := univ.sum_erase_add k (mem_univ i)
  rw [hsum] at he
  have hz : (∑ j ∈ univ.erase i, k j) = 0 := by omega
  have hi' : k i = 1 := by omega
  refine ⟨i, by rw [hk, hi', mul_one], fun j hj => ?_⟩
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (k j))).mp hz
  rw [hk, hz' _ (mem_erase.mpr ⟨hj, mem_univ j⟩), mul_zero]

theorem pure_powers (p : ι → ℕ) (hp : ∀ i, 0 < p i)
    (hc : Pairwise fun i j => (p i).Coprime (p j))
    {H : ℝ} (hH : 0 < H) (w : List ι) :
    cost (fun i => H / p i) w = H ↔ ∃ i, w = List.replicate (p i) i := by
  constructor
  · intro hw
    rw [cost_counts] at hw
    have he : (∑ i, (w.count i : ℝ) / p i) = 1 := by
      apply mul_left_cancel₀ hH.ne'
      rw [Finset.mul_sum, mul_one]
      refine Eq.trans ?_ hw
      apply sum_congr rfl
      intro i _
      ring
    obtain ⟨i, hi, h⟩ := pure_counts p w.count hp hc he
    have hlen : w.count i = w.length := by
      apply List.count_eq_length.mpr
      intro j hj
      by_contra hn
      exact List.not_mem_of_count_eq_zero (h j (Ne.symm hn)) hj
    exact ⟨i, by rw [← hi]; exact (List.replicate_count_eq_of_count_eq_length hlen).symm⟩
  · rintro ⟨i, rfl⟩
    have hi : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne'
    rw [cost_replicate]
    field_simp
end Pure


section Position

/-- Costs scaled by the odd integer 2N+1. The zero symbol is `none`,
and is different from the external base letter of cost zero. -/
def weight (m : ι → ℕ) (N : ℕ) : Option ι → ℕ
  | none => 2
  | some i => 2 * N + 1 - 2 * m i

def mass (m : ι → ℕ) (N : ℕ) (w : List (Option ι)) : ℕ :=
  (w.map (weight m N)).sum

def labelCost (m : ι → ℕ) (N : ℕ) : Option ι → ℝ
  | none => 1 / ((N : ℝ) + 1/2)
  | some i => 1 - m i / ((N : ℝ) + 1/2)

variable (m : ι → ℕ) {N : ℕ}

@[simp] theorem mass_cons (i : Option ι) (w : List (Option ι)) :
    mass m N (i :: w) = weight m N i + mass m N w := by simp [mass]

@[simp] theorem mass_append (u v : List (Option ι)) :
    mass m N (u ++ v) = mass m N u + mass m N v := by simp [mass]

@[simp] theorem mass_zero (n : ℕ) :
    mass m N (List.replicate n none) = 2 * n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [List.replicate_succ, mass_cons, ih, weight]; omega

theorem cost_mass (hN : ∀ i, 2 * m i < N) (w : List (Option ι)) :
    cost (labelCost m N) w * (2 * (N : ℝ) + 1) = mass m N w := by
  induction w with
  | nil => simp [mass, cost]
  | cons a w ih =>
    rw [mass_cons, cost_cons, add_mul, ih, Nat.cast_add]
    congr 1
    cases a with
    | none =>
      simp only [labelCost, weight, Nat.cast_ofNat]
      field_simp
    | some i =>
      have hi : 2 * m i ≤ 2 * N + 1 := by have := hN i; omega
      simp only [labelCost, weight, Nat.cast_sub hi, Nat.cast_mul, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one]
      field_simp

/-- Any word of cost strictly below one half consists of zeros. -/
theorem low_mass (hN : ∀ i, 2 * m i < N) (w : List (Option ι))
    (hw : mass m N w ≤ N) : w = List.replicate w.length none := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [mass_cons] at hw
    cases a with
    | none =>
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (none :: ·) (ih (by omega))
    | some i =>
      rw [weight] at hw
      have := hN i
      omega

theorem below_or_top (hN : ∀ i, 2 * m i < N) (w : List (Option ι))
    (hw : mass m N w ≤ 2 * N + 1) :
    (∃ k ≤ N, w = List.replicate k none) ∨
      ∃ i k s, k + s ≤ m i ∧
        w = List.replicate k none ++ some i :: List.replicate s none := by
  induction w with
  | nil => exact .inl ⟨0, Nat.zero_le _, rfl⟩
  | cons a w ih =>
    rw [mass_cons] at hw
    cases a with
    | some i =>
      rw [weight] at hw
      have hi := hN i
      have he := low_mass m hN w (by omega)
      have hz := mass_zero (N := N) m w.length
      have hh := congrArg (mass m N) he
      exact .inr ⟨i, 0, w.length, by omega, congrArg (some i :: ·) he⟩
    | none =>
      rw [weight] at hw
      rcases ih (by omega) with ⟨k, _, rfl⟩ | ⟨i, k, s, _, rfl⟩
      · rw [mass_zero] at hw
        exact .inl ⟨k+1, by omega, by rw [List.replicate_succ]⟩
      · rw [mass_append, mass_zero, mass_cons, weight, mass_zero] at hw
        have hi := hN i
        exact .inr ⟨i, k+1, s, by omega, by rw [List.replicate_succ, List.cons_append]⟩

def position (i : ι) (k : ℕ) : List (Option ι) :=
  List.replicate k none ++ some i :: List.replicate (m i - k) none

/-- The list of all top words in §10.2, with the real letter costs of the paper. -/
theorem top_positions (hN : ∀ i, 2 * m i < N) (w : List (Option ι)) :
    cost (labelCost m N) w = 1 ↔ ∃ i, ∃ k ≤ m i, w = position m i k := by
  have eq : cost (labelCost m N) w = 1 ↔ mass m N w = 2 * N + 1 := by
    rw [← mul_left_inj' (by positivity : (2 * (N : ℝ) + 1) ≠ 0),
        cost_mass m hN w, one_mul]
    exact_mod_cast (Iff.rfl : mass m N w = 2*N + 1 ↔ mass m N w = 2*N + 1)
  rw [eq]
  constructor
  · intro hw
    rcases below_or_top m hN w hw.le with ⟨k, _, rfl⟩ | ⟨i, k, s, _, rfl⟩
    · rw [mass_zero] at hw
      omega
    · rw [mass_append, mass_zero, mass_cons, weight, mass_zero] at hw
      have hi := hN i
      exact ⟨i, k, by omega, by unfold position; rw [show m i - k = s by omega]⟩
  · rintro ⟨i, k, hk, rfl⟩
    rw [position, mass_append, mass_zero, mass_cons, weight, mass_zero]
    have hi := hN i
    omega

theorem position_inj (i j : ι) (k l : ℕ) :
    position m i k = position m j l ↔ i = j ∧ k = l := by
  constructor
  · unfold position
    generalize m i - k = s, m j - l = t
    induction k generalizing l with
    | zero =>
      cases l with
      | zero => simp; aesop
      | succ l => simp [List.replicate_succ]
    | succ k ih =>
      cases l with
      | zero => simp [List.replicate_succ]
      | succ l =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
        intro h
        exact ⟨(ih l h).1, congrArg Nat.succ (ih l h).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Position

end SynchronousBinary.Tsirelson.Word
