import SynchronousBinary.Tsirelson.Word
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card

/-! Counting words and deriving the cancellation in (10.6) before taking limits. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset

variable {ι : Type*} (m : ι → ℕ)

/-- Every legal position contributes a distinct top coordinate. -/
def topEquiv {N : ℕ} (hN : ∀ i, 2 * m i < N) :
    (Σ i, Fin (m i + 1)) ≃ {w | cost (labelCost m N) w = 1} :=
  Equiv.ofBijective
    (fun p => ⟨position m p.1 p.2,
      (top_positions m hN _).mpr ⟨p.1, p.2, Nat.le_of_lt_succ p.2.isLt, rfl⟩⟩) (by
    constructor
    · rintro ⟨i, k⟩ ⟨j, l⟩ he
      obtain ⟨rfl, hkl⟩ := (position_inj m i j k l).mp (congrArg Subtype.val he)
      rw [Fin.ext hkl]
    · rintro ⟨w, hw⟩
      obtain ⟨i, k, hk, rfl⟩ := (top_positions m hN w).mp hw
      exact ⟨⟨i, ⟨k, Nat.lt_succ_of_le hk⟩⟩, rfl⟩)

/-- One pair of paths shares all zero edges up to the earlier distinguished
letter. At the next edge the coefficient depends on which letter comes first.
Use prefix lengths for B and suffix lengths for C in (10.5). -/
def pairCost (b e a c : ℝ) (k l : ℕ) : ℝ :=
  b * (min k l : ℕ) + if k = l then e else if k < l then a else c

theorem pair_cost_sum (b e a c : ℝ) (k l : ℕ) :
    (∑ p ∈ range (min k l + 1),
      if p < k ∧ p < l then b else if p = k ∧ p = l then e else if p = k then a else c) =
      pairCost b e a c k l := by
  rw [sum_range_succ]
  have hz : (∑ p ∈ range (min k l),
      if p < k ∧ p < l then b else if p = k ∧ p = l then e else if p = k then a else c) =
      b * (min k l : ℕ) := by
    calc
      _ = ∑ _p ∈ range (min k l), b := by
        apply sum_congr rfl
        intro p hp
        rw [if_pos (lt_min_iff.mp (mem_range.mp hp))]
      _ = _ := by simp [mul_comm]
  rw [hz, pairCost]
  rcases lt_trichotomy k l with h | h | h
  · simp [h, h.ne, min_eq_left h.le]
  · simp [h]
  · simp [h, h.ne, h.ne', not_lt.mpr h.le, min_eq_right h.le]

/-- Real version of the triangular counts in (10.5). -/
def tri (x : ℝ) := x * (x - 1) / 2
def remSteps (j : ι) (k : ℕ) : ℝ := ↑(m j - k : ℕ)

theorem rem_step (j : ι) (k : ℕ) (hk : k < m j) :
    remSteps m j k = remSteps m j (k+1) + 1 := by
  unfold remSteps
  exact_mod_cast (show m j - k = m j - (k + 1) + 1 by omega)

theorem rem_tri_step (j : ι) (k : ℕ) :
    tri (remSteps m j k) - tri (remSteps m j (k+1)) = remSteps m j (k+1) := by
  by_cases hk : k < m j
  · rw [rem_step m j k hk]; unfold tri; ring
  · have h₀ : m j - k = 0 := by omega
    have h₁ : m j - (k+1) = 0 := by omega
    simp [remSteps, h₀, h₁]

theorem lower_continuations (j : ι) (k : ℕ) :
    (∑ l ∈ range (m j - k), (l : ℝ)) = tri (remSteps m j k) := by
  unfold remSteps
  generalize m j - k = n
  induction n with
  | zero => simp [tri]
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; unfold tri; ring

section
variable [Fintype ι] (N : ℕ) (b : ℝ) (z : ι → ℝ) (D : ι → ι → ℝ)

def nZero (k : ℕ) : ℝ := N - (k : ℝ) + ∑ j, tri (remSteps m j k)

def phi (i : ι) (k : ℕ) : ℝ :=
  (∑ p ∈ range k, (b * nZero m N p + ∑ j, z j * remSteps m j p)) +
  z i * nZero m N k + (∑ j, D i j * remSteps m j k) + b * tri (remSteps m i k)

theorem nZero_step (k : ℕ) :
    nZero m N (k+1) - nZero m N k = -1 - ∑ j, remSteps m j (k+1) := by
  have h : ∑ j, remSteps m j (k+1) =
      (∑ j, tri (remSteps m j k)) - ∑ j, tri (remSteps m j (k+1)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => (rem_tri_step m j k).symm)
  unfold nZero
  rw [Nat.cast_succ, h]
  ring

def jump (i j : ι) (k : ℕ) : ℝ :=
  if k < m j then (z j - z i) * ((m j : ℝ) - k - 1) + z j - D i j else 0

omit [Fintype ι] in
theorem jump_eq (i j : ι) (k : ℕ) :
    jump m z D i j k = z j * remSteps m j k - z i * remSteps m j (k+1) +
      (D i j * remSteps m j (k+1) - D i j * remSteps m j k) := by
  unfold jump
  split
  · rename_i hk
    rw [rem_step m j k hk, remSteps, Nat.cast_sub hk, Nat.cast_succ]
    ring
  · rename_i hk
    have h₀ : m j - k = 0 := by omega
    have h₁ : m j - (k+1) = 0 := by omega
    simp [remSteps, h₀, h₁]

variable [DecidableEq ι]

/-- Formula (10.6), retaining the complete finite error. Here `z j = D 0 j`. -/
theorem phi_difference (i : ι) (k : ℕ) (hk : k < m i) :
    phi m N b z D i (k+1) - phi m N b z D i k =
      b * N - D i i + (∑ j ∈ univ.erase i, jump m z D i j k) +
        b * (1 - m i + ∑ j, tri (remSteps m j k)) := by
  have hj : (∑ j, jump m z D i j k) =
      (∑ j, z j * remSteps m j k) - z i * (∑ j, remSteps m j (k+1)) +
        ((∑ j, D i j * remSteps m j (k+1)) - ∑ j, D i j * remSteps m j k) := by
    simp_rw [jump_eq, sum_add_distrib, sum_sub_distrib, mul_sum]
  have hz : jump m z D i i k = z i - D i i := by simp [jump, hk]
  rw [← sum_erase_add _ _ (mem_univ i), hz] at hj
  have htri := rem_tri_step m i k
  have hn := nZero_step m N k
  have hs : remSteps m i (k+1) = (m i : ℝ) - k - 1 := by
    rw [remSteps, Nat.cast_sub hk, Nat.cast_succ]; ring
  unfold phi
  rw [sum_range_succ]
  have ha : nZero m N k = (N : ℝ) - k + ∑ j, tri (remSteps m j k) := rfl
  rw [show nZero m N (k+1) = _ from sub_eq_iff_eq_add.mp hn,
      show tri (remSteps m i (k+1)) = tri (remSteps m i k) - remSteps m i (k+1) by linarith only [htri],
      show (∑ j ∈ univ.erase i, jump m z D i j k) = _ from eq_sub_iff_add_eq.mpr hj,
      hs, ha]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Subtracting the common row term yields exactly (10.10). -/
theorem row_adjustment (g i j : ι) (k : ℕ) :
    jump m z D i j k =
      if k < m j then
        ((z g - z i) - (z g - z j)) * ((m j : ℝ) - k - 1) +
        (z g - z i) - (D i j - z i - z j + z g)
      else 0 := by
  unfold jump
  split <;> ring

end
end SynchronousBinary.Tsirelson.Word
