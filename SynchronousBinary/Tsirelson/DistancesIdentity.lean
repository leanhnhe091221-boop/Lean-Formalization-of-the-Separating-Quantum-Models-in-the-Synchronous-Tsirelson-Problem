import SynchronousBinary.Tsirelson.DistancesDefs

/-! Exact bilinear form of (15.4), retaining the final singleton in Q. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Matrix
set_option maxHeartbeats 1000000

namespace Partial
variable {d n : ℕ}
def acc (X : Mat d) (k : ℕ) := ∑ j, if j.val < k then X j j else 0
def p (X : Mat d) (k : ℕ) := if k % 2 = 1 then acc X (k+1) else -acc X k
def q (X : Mat d) (k : ℕ) := if k % 2 = 1 then -acc X k else acc X (k+1)

theorem eq_p (X : Mat d) : chainP X = diagonal fun i => p X i.val := by
  unfold chainP
  congr 1
  funext i
  have h₁ : Finset.Iic i = Finset.univ.filter (fun j : Fin d => j.val < i.val+1) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
  have h₂ : Finset.Iio i = Finset.univ.filter (fun j : Fin d => j.val < i.val) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  simp only [p, acc, h₁, h₂, Finset.sum_filter]

theorem acc_step (X : Mat d) (i : Fin d) : acc X (i.val+1) = X i i + acc X i.val := by
  unfold acc
  rw [← Finset.sum_ite_eq' Finset.univ i (fun j => X j j) |>.trans (if_pos (Finset.mem_univ i))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h]
  · have h' : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [h, h']

theorem eq_q (X : Mat d) : chainQ X = diagonal fun i => q X i.val := by
  rw [chainQ, eq_p, diagonal_sub]
  congr 1
  funext i
  simp only [Matrix.diag, p, q, acc_step]
  split_ifs <;> ring

theorem sum_p (X Y : Mat d) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n+1), p X i * p Y i =
      2 * ∑ j ∈ Finset.range n, acc X (2*j+2) * acc Y (2*j+2) := by
  induction n with
  | zero => simp [p,acc]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    simp only [p,if_pos (show (2*n+1)%2 = 1 by omega), if_neg (show ¬(2*n+1+1)%2 = 1 by omega)]
    ring

theorem sum_q (X Y : Mat d) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), q X i * q Y i =
      2 * ∑ j ∈ Finset.range n, acc X (2*j+1) * acc Y (2*j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    simp only [q, if_pos (show (2*n+1)%2 = 1 by omega), if_neg (show ¬(2*n)%2 = 1 by omega)]
    ring

theorem trace_p (X Y : Mat (2*n+1)) :
    trace (chainP X * chainP Y) =
      2 * ∑ j ∈ Finset.range n, acc X (2*j+2) * acc Y (2*j+2) := by
  rw [eq_p,eq_p,diagonal_mul_diagonal,trace_diagonal]
  exact (Fin.sum_univ_eq_sum_range (fun i => p X i * p Y i) _).trans (sum_p X Y n)

theorem trace_q (X Y : Mat (2*n+1)) :
    trace (chainQ X * chainQ Y) =
      2 * (∑ j ∈ Finset.range n, acc X (2*j+1) * acc Y (2*j+1)) + trace X * trace Y := by
  rw [eq_q,eq_q,diagonal_mul_diagonal,trace_diagonal,
      Fin.sum_univ_eq_sum_range (fun i => q X i * q Y i), Finset.sum_range_succ, sum_q]
  simp only [q, if_neg (show ¬(2*n)%2 = 1 by omega), acc, if_pos (Fin.isLt _)]
  rfl

end Partial

open Partial
variable {n : ℕ}

theorem chain_kernel (X Y : Mat (2*n+1)) {lam nu Λ : ℝ} (hl : 0 < lam)
    (hr : (lam + nu)/(2*lam) = 1/Λ) :
    (lam * trace (chainP X * chainP Y) + nu * trace (chainQ X * chainQ Y)) / (2*lam) -
      nu / (2*lam) * (trace X * trace Y) =
    ∑ i, ∑ j, X i i * Y j j * kernel n (max i.val j.val) Λ := by
  have hnu : nu = lam * (2/Λ - 1) := by
    have h := (div_eq_iff (by positivity : (2:ℝ)*lam ≠ 0)).mp hr
    linear_combination h
  rw [trace_p, trace_q]
  calc
    _ = (∑ j ∈ Finset.range n, acc X (2*j+2) * acc Y (2*j+2)) +
        (2/Λ-1) * ∑ j ∈ Finset.range n, acc X (2*j+1) * acc Y (2*j+1) := by
      rw [hnu]
      field_simp
      ring
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_comm]
      unfold acc kernel
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro r _
      simp only [max_le_iff, Nat.lt_succ_iff]
      split_ifs <;> first | tauto | ring

theorem chain_kernel_rank_one (x y : Fin (2*n+1) → ℝ) (hx : ∑ i, x i ^ 2 = 1)
    (hy : ∑ i, y i ^ 2 = 1) {lam nu Λ : ℝ} (hl : 0 < lam)
    (hr : (lam + nu)/(2*lam) = 1/Λ) :
    let X := vecMulVec x x
    let Y := vecMulVec y y
    (lam * trace (chainP X * chainP Y) + nu * trace (chainQ X * chainQ Y)) / (2*lam) -
      nu / (2*lam) = kernelPair x y Λ := by
  simpa only [kernelPair, trace, diag, vecMulVec_apply, ← sq, hx, hy, one_pow, mul_one] using
    chain_kernel (vecMulVec x x) (vecMulVec y y) hl hr

end SynchronousBinary.Tsirelson.Band
