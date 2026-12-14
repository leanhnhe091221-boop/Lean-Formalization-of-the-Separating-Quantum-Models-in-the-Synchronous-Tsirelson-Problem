import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic

/-! The algebraic part of the central path calculation. In particular the left
and right PVMs are **not** assumed to commute: both off-diagonal blocks contain
the same complex parameter, and their order matters. -/
noncomputable section
namespace SynchronousBinary.Six.Path
open Finset

/-- Scalar Green kernel of the free nearest-neighbour path. -/
def green (z : ℂ) (k : ℤ) := (z⁻¹-z)⁻¹ * z^k.natAbs

theorem green_recurrence (z : ℂ) (hz : z ≠ 0) (hg : z⁻¹-z ≠ 0) (k : ℤ) :
    (z + z⁻¹) * green z k - green z (k-1) - green z (k+1) = if k = 0 then 1 else 0 := by
  have step (n : ℕ) : (z+z⁻¹)*z^(n+1) = z^n+z^(n+2) := by
    rw [add_mul, pow_succ' z n, ← mul_assoc z⁻¹ z, inv_mul_cancel₀ hz, one_mul, ← mul_assoc]
    ring
  have off (n : ℕ) : (z+z⁻¹)*((z⁻¹-z)⁻¹*z^(n+1)) - (z⁻¹-z)⁻¹*z^n - (z⁻¹-z)⁻¹*z^(n+2) = 0 := by
    linear_combination (z⁻¹-z)⁻¹ * step n
  cases k with
  | ofNat n =>
    cases n with
    | zero =>
      change (z+z⁻¹)*((z⁻¹-z)⁻¹*z^0) - (z⁻¹-z)⁻¹*z^1 - (z⁻¹-z)⁻¹*z^1 = 1
      simpa [mul_add, pow_one, pow_zero, mul_one] using (show
        (z+z⁻¹)*(z⁻¹-z)⁻¹ - (z⁻¹-z)⁻¹*z - (z⁻¹-z)⁻¹*z = 1 by
        linear_combination mul_inv_cancel₀ hg)
    | succ n =>
      have h0 : (Int.ofNat (n+1)) ≠ 0 := by change (↑(n+1) : ℤ) ≠ 0; omega
      have hl : (Int.ofNat (n+1)-1).natAbs = n := by
        change ((↑(n+1) : ℤ)-1).natAbs = _
        rw [show (↑(n+1):ℤ)-1 = (n:ℤ) by omega]; rfl
      have hr : (Int.ofNat (n+1)+1).natAbs = n+2 := by
        change ((↑(n+1):ℤ)+1).natAbs = _
        rw [show (↑(n+1):ℤ)+1 = ((n+2:ℕ):ℤ) by omega]; rfl
      simpa only [green, if_neg h0, hl, hr, show (Int.ofNat (n+1)).natAbs = n+1 from rfl] using off n
  | negSucc n =>
    have e : (Int.negSucc n + 1).natAbs = n := by cases n <;> rfl
    have H := off n
    rw [sub_sub, add_comm ((z⁻¹-z)⁻¹*z^n), ← sub_sub] at H
    have f : (Int.negSucc n - 1).natAbs = n+2 := by rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]; rfl
    simpa only [green, e, f, Int.natAbs_negSucc, Int.negSucc_ne_zero, if_false] using H

variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [Algebra ℂ A]

/-- Partition of the identity, with orthogonal *ordered* products. -/
structure Partition (I A : Type*) [Fintype I] [Ring A] where
  proj : I → A
  idem : ∀ i, proj i * proj i = proj i
  orth : ∀ i j, i ≠ j → proj i * proj j = 0
  total : ∑ i, proj i = 1

def field (F : Partition I A) (u : I → ℂ) := ∑ i, u i • F.proj i

private theorem same_side (F : Partition I A) (coeff : I → I → ℂ) (g : ℂ)
    (hd : ∀ i, coeff i i = g) :
    (∑ i, ∑ j, coeff i j • (F.proj i * F.proj j)) = g • (1:A) := by
  classical
  rw [← F.total, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, F.idem, hd]
  · intro j _ hij; rw [F.orth _ _ (Ne.symm hij), smul_zero]
  · simp

private theorem cross_side (F : Partition I A) (E : Partition J A) (u : I → ℂ) (v : J → ℂ) (g : ℂ) :
    (∑ i, ∑ j, (g*(u i*v j)) • (F.proj i*E.proj j)) = g • (field F u * field E v) := by
  simp only [field, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (u _) (v _)]

private theorem field_sq (F : Partition I A) (u : I → ℂ) : (field F u)^2 = field F (fun i => u i ^ 2) := by
  classical
  rw [sq, field, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, F.idem, sq]
  · intro j _ hj; simp only [smul_mul_assoc, mul_smul_comm, F.orth _ _ (Ne.symm hj), smul_zero]
  · simp

/-- The folded diagonal resolvent on each side, and its two cross blocks, for the
kernel `g ζ^distance`. Cross distances have opposite spatial endpoints but add
in both directions. -/
theorem folded_resolvent_blocks (F : Partition I A) (E : Partition J A)
    (l : I → ℕ) (r : J → ℕ) (z g : ℂ) :
    (∑ i, ∑ j, (g*z^(Int.ofNat (l i)-Int.ofNat (l j)).natAbs) • (F.proj i*F.proj j)) = g • (1:A) ∧
    (∑ i, ∑ j, (g*z^(Int.ofNat (r i)-Int.ofNat (r j)).natAbs) • (E.proj i*E.proj j)) = g • (1:A) ∧
    (∑ i, ∑ j, (g*z^(l i+r j)) • (F.proj i*E.proj j)) =
      g • (field F (fun i => z^l i)*field E (fun j => z^r j)) ∧
    (∑ j, ∑ i, (g*z^(r j+l i)) • (E.proj j*F.proj i)) =
      g • (field E (fun j => z^r j)*field F (fun i => z^l i)) := by
  refine ⟨same_side F _ g (by simp), same_side E _ g (by simp), ?_, ?_⟩
  · simpa only [pow_add] using cross_side F E (fun i => z^l i) (fun j => z^r j) g
  · simpa only [pow_add] using cross_side E F (fun j => z^r j) (fun i => z^l i) g

/-- Equality is termwise in the logarithmic determinant expansion. -/
theorem schur_interaction_powers (τ : A →ₗ[ℂ] ℂ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (F : Partition I A) (E : Partition J A) (u : I → ℂ) (v : J → ℂ) (n : ℕ) :
    let U := field F u
    let V := field E v
    τ (((U*V)*(V*U))^n) = τ ((field F (fun i => u i^2)*field E (fun j => v j^2))^n) := by
  let U := field F u
  let V := field E v
  rw [← field_sq, ← field_sq]
  change τ (((U*V)*(V*U))^n) = τ ((U^2*V^2)^n)
  have cycle (x y : A) : τ ((x*y)^n) = τ ((y*x)^n) := by
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, ← mul_assoc, mul_pow_mul, hτ, ← mul_assoc, ← pow_succ']
  convert cycle (U*V^2) U using 2 <;> simp only [sq, mul_assoc]

end SynchronousBinary.Six.Path
