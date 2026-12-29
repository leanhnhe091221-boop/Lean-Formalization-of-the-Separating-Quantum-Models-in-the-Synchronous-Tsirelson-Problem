import SynchronousBinary.Tsirelson.ThresholdPositions
import SynchronousBinary.Tsirelson.Threshold

/-! Explicit position coefficients, including the long filler group of Proposition 11.2. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Word Finset
open scoped ComplexOrder

namespace Positions
variable (n d : ℕ)

def lengths : Fin 5 → ℕ := ![n,n,0,0,n+d]
abbrev J := Pos (lengths n d)
def base (i : Fin 4) : J n d := ⟨i.castSucc, 0⟩
def test (k : Fin n) : J n d := ⟨0, k.succ⟩
def skip (k : Fin n) : J n d := ⟨1, k.succ⟩
def aux (j : Fin (n+d+1)) : J n d := ⟨4, j⟩

theorem sum_split {A : Type*} [AddCommMonoid A] (f : J n d → A) :
    ∑ v, f v = (∑ i, f (base n d i)) + (∑ k, f (test n d k)) +
      (∑ k, f (skip n d k)) + ∑ j, f (aux n d j) := by
  rw [Fintype.sum_sigma]
  rw [show (∑ i : Fin 5, ∑ j, f ⟨i,j⟩) =
    (∑ j, f ⟨0,j⟩) + (∑ j, f ⟨1,j⟩) + (∑ j, f ⟨2,j⟩) +
    (∑ j, f ⟨3,j⟩) + (∑ j, f ⟨4,j⟩) by rw [Fin.sum_univ_five]]
  rw [Fin.sum_univ_four]
  change (∑ j : Fin (n+1), f ⟨0,j⟩) + (∑ j : Fin (n+1), f ⟨1,j⟩) +
    (∑ j : Fin 1, f ⟨2,j⟩) + (∑ j : Fin 1, f ⟨3,j⟩) + _ = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun j : Fin (n+1) => f ⟨1,j⟩),
    Fin.sum_univ_one, Fin.sum_univ_one]
  change (f (base n d 0) + ∑ k, f (test n d k)) +
    (f (base n d 1) + ∑ k, f (skip n d k)) + f (base n d 2) + f (base n d 3) +
    (∑ j, f (aux n d j)) = _
  abel

theorem card : Fintype.card (J n d) = 5 + 3*n + d := by
  have h := sum_split n d (fun _ => (1:ℕ))
  simp only [sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

variable (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ)
  (b : Fin 4 → ℝ) (ℓ : ℝ)
def slope (i j : Fin 5) (k : ℕ) :=
  if k < lengths n d j then
    (t i - t j) * ((lengths n d j : ℝ) - k - 1) + t i - C i j else 0

/-- The part of the filler slope independent of the length of its tail. -/
def drift (k : ℕ) :=
  if k < n then
    ((t 4 - t 0) * ((n:ℝ) - k - 1) + t 4 - C 4 0) +
    ((t 4 - t 1) * ((n:ℝ) - k - 1) + t 4 - C 4 1)
  else 0

def incident := (∑ i : Fin 4, |C i.castSucc 4|) +
  ∑ _ : Fin n, (|C 0 4| + |t 0|)

def budget := 1 + incident n C t + ∑ k ∈ range n, |drift n C t k|

theorem budget_pos : 0 < budget n C t := by
  unfold budget incident
  positivity

def fee (k : ℕ) : ℝ :=
  (((n:ℝ)+d)-k) * (budget n C t / d) +
    ∑ j ∈ range k, drift n C t j - ∑ j ∈ range n, drift n C t j

def free (i : Fin 5) : ℝ :=
  if i = 0 then ℓ - (slope n d C t 0 1 0 + slope n d C t 0 4 0)
  else - (budget n C t / d)

def charge (k : ℕ) : ℝ := b 0 + ℓ * k + (t 1 - 2 * t 0) * ((k:ℝ) * (k - 1 : ℝ) / 2)

def f (v : J n d) : ℝ :=
  if v.1 = 0 then charge t b ℓ v.2.val
  else if v.1 = 4 then fee n d C t v.2.val
  else if h : v.1.val < 4 then b ⟨v.1.val, h⟩ else 0

@[simp] theorem f_base (i : Fin 4) : f n d C t b ℓ (base n d i) = b i := by
  fin_cases i <;> simp [f, base, charge]

@[simp] theorem f_test (k : Fin n) :
    f n d C t b ℓ (test n d k) = charge t b ℓ (k.val + 1) := by simp [f, test]

@[simp] theorem f_aux (j : Fin (n+d+1)) :
    f n d C t b ℓ (aux n d j) = fee n d C t j.val := by simp [f, aux]

theorem f_diff (ht : t 4 = 0) (i : Fin 5) (hi : i = 0 ∨ i = 4)
    (k : ℕ) (hk : k < lengths n d i) :
    f n d C t b ℓ ⟨i, ⟨k+1, by omega⟩⟩ - f n d C t b ℓ ⟨i, ⟨k, by omega⟩⟩ =
      free n d C t ℓ i + ∑ j ∈ univ.erase i, slope n d C t i j k := by
  rw [sum_erase_eq_sub (mem_univ i), Fin.sum_univ_five]
  rcases hi with rfl | rfl
  · change k < n at hk
    have hd : k < n+d := by omega
    have hn : 0 < n := by omega
    have hd' : 0 < n+d := by omega
    simp [f, charge, free, slope, lengths, hk, hn, hd, hd', ht]
    ring
  · simp [f, fee, free, slope, lengths, sum_range_succ, drift]
    split_ifs <;> ring

theorem fee_tail (k : ℕ) (hk : n ≤ k) :
    fee n d C t k = (((n:ℝ)+d)-k) * (budget n C t / d) := by
  have e : (∑ j ∈ range n, drift n C t j) = ∑ j ∈ range k, drift n C t j := by
    refine sum_subset (range_mono hk) ?_
    intro j _ hj
    simp [drift, show ¬j < n from fun h => hj (mem_range.mpr h)]
  unfold fee
  rw [e, add_sub_cancel_right]

theorem fee_front (hd : 0 < d) (k : ℕ) (hk : k ≤ n) :
    incident n C t ≤ fee n d C t k := by
  let z := drift n C t
  have ha : (∑ j ∈ range n, z j) - ∑ j ∈ range k, z j ≤ ∑ j ∈ range n, |z j| := by
    rw [← sum_sdiff_eq_sub (range_mono hk)]
    exact (sum_le_sum (fun j _ => le_abs_self (z j))).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : budget n C t ≤ (((n:ℝ)+d)-k) * (budget n C t / d) := by
    calc
      _ = (d:ℝ) * (budget n C t / d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : (k:ℝ) ≤ n := by exact_mod_cast hk
                                              linarith) (div_nonneg (budget_pos _ _ _).le hd'.le)
  change (∑ j ∈ range n, drift n C t j) - ∑ j ∈ range k, drift n C t j ≤ _ at ha
  unfold fee
  have hB : budget n C t = 1 + incident n C t + ∑ j ∈ range n, |z j| := rfl
  linarith only [he, ha, hB]

end Positions
end SynchronousBinary.Tsirelson.Threshold
