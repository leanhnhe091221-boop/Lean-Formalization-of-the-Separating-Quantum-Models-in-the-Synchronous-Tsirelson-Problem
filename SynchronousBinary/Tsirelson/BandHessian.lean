import SynchronousBinary.Tsirelson.ResponseAlgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! §13.1. Explicit chain Hessian in the physical coordinates. In Lean,
division by zero is zero. Thus the diagonal of J and all off-matching
entries of the unrotated derivatives vanish by definition. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Response Matrix
variable {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def chainP (X : Mat d) : Mat d :=
  diagonal fun i => if i.val % 2 = 1 then ∑ k ∈ Finset.Iic i, X k k
    else -(∑ k ∈ Finset.Iio i, X k k)

def chainQ (X : Mat d) : Mat d := diagonal X.diag - chainP X

def chainJ (D X : Mat d) : Mat d := Matrix.of fun i j => X i j / (D j j - D i i)

def rootT (D T X : Mat d) : Mat d :=
  Matrix.of fun i j => -(D i i * chainP X i i) / T i j

def rootR (b : ℝ) (D R X : Mat d) : Mat d :=
  Matrix.of fun i j => -((b-D i i) * chainQ X i i) / R i j

def chainHessian (b lam nu p q h : ℝ) (D T R X : Mat d) : ℝ :=
  let P := chainP X
  let Q := chainQ X
  let J := chainJ D X
  let T' := rootT D T X
  let R' := rootR b D R X
  let K := multiplier b lam nu p q h D T R
  let V := p • T + q • R
  lam * trace (P*P) + nu * trace (Q*Q) - trace ((K-V) * bracket J (P-Q)) +
    p * trace (X * (bracket J T + (T'+T'))) +
    q * trace (X * (-bracket J R + (R'+R'))) -
    h * trace (bracket J T * bracket J R) -
    2*h * trace (T' * bracket J R) + 2*h * trace (bracket J T * R')

theorem chainJ_off (D X : Mat d) : ∀ i, chainJ D X i i = 0 := by
  intro i
  simp [chainJ]

theorem chain_decomp (x : Fin d → ℝ) (hx : Function.Injective x) (X : Mat d) :
    X = bracket (chainJ (diagonal x) X) (diagonal x) + chainP X + chainQ X := by
  ext i j
  simp only [chainQ, bracket,Matrix.add_apply,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,chainJ,Matrix.of_apply,Matrix.diagonal_apply_eq]
  by_cases h : i = j
  · subst j
    simp
  · have he : x j - x i ≠ 0 := sub_ne_zero.mpr (hx.ne (Ne.symm h))
    rw [Matrix.diagonal_apply_ne _ h]
    field_simp
    ring

end SynchronousBinary.Tsirelson.Band
