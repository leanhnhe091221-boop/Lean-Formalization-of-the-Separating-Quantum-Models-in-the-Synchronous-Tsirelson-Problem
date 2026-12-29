import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! The visible field coefficients of §9.1 and the algebraic derivatives
at the diagonal field of §9.2. The trace may be the real part of a
complex trace, with no dimensional restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

section Traces
variable {R : Type*} [Ring R] [Algebra ℝ R]
variable (τ : R →ₗ[ℝ] ℝ) (cyc : ∀ x y, τ (x * y) = τ (y * x))

include cyc in
theorem trace_cube (T A : R) :
    τ ((T-A)^3) = τ (T^3) - 3 * τ (T^2 * A) + 3 * τ (T * A^2) - τ (A^3) := by
  have h₁ : τ (T * (A * T)) = τ (T * (T * A)) := by
    rw [← mul_assoc, cyc (T*A) T]
  have h₂ : τ (A * (T * T)) = τ (T * (T * A)) := by
    rw [cyc A (T*T), mul_assoc]
  have h₃ : τ (A * (T * A)) = τ (T * (A * A)) := by
    rw [cyc A (T*A), mul_assoc]
  have h₄ : τ (A * (A * T)) = τ (T * (A * A)) := by
    rw [← mul_assoc, cyc (A*A) T]
  simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, map_sub, mul_assoc,
    h₁, h₂, h₃, h₄]
  ring

include cyc in
theorem symmetry_pair_cube (S U : R) (a b : ℝ) (hS : S * S = 1) (hU : U * U = 1) :
    τ ((a • S + b • U)^3) =
      (a^3 + 3*a*b^2) * τ S + (b^3 + 3*b*a^2) * τ U := by
  have h := trace_cube τ cyc (a • S) (-(b • U))
  rw [sub_neg_eq_add] at h
  simp only [pow_succ, pow_zero, one_mul, neg_mul, mul_neg, neg_neg,
    smul_mul_assoc, mul_smul_comm, hS, hU, one_mul, mul_one,
    map_neg, map_smul, smul_eq_mul] at h
  rw [pow_succ, sq, h]
  ring

theorem affine_projection_square (P : R) (hP : P * P = P) (c t : ℝ) :
    (c • (1 : R) + t • P)^2 = c^2 • (1 : R) + (2*c*t + t^2) • P := by
  rw [sq]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP]
  module

theorem affine_projection_cube (P : R) (hP : P * P = P) (c t : ℝ) :
    (c • (1 : R) + t • P)^3 = c^3 • (1 : R) + (3*c^2*t + 3*c*t^2 + t^3) • P := by
  rw [pow_succ, affine_projection_square P hP]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP]
  module

include cyc in
/-- The cubic expansion reconstructs the only extra pairing needed for
the quadratic term of (9.1). Use c = b − tρ. -/
theorem recover_square (P A B : R) (hP : P * P = P) (c t : ℝ) (ht : t ≠ 0)
    (h : A + B = c • (1 : R) + t • P) :
    τ (P * A^2) =
      (τ (B^3) - c^3 * τ 1 - (3*c^2*t + 3*c*t^2 + t^3) * τ P +
      3 * (c^2 * τ A + (2*c*t + t^2) * τ (P*A)) -
      3*c * τ (A^2) + τ (A^3)) / (3*t) := by
  have hc := trace_cube τ cyc (c • (1:R) + t • P) A
  rw [show c • (1:R) + t • P - A = B by rw [← h, add_sub_cancel_left],
    affine_projection_cube P hP, affine_projection_square P hP] at hc
  simp only [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul] at hc
  field_simp
  linarith

include cyc in
theorem trace_anticommutator (A H G : R) (h : ℝ) (ha : A*H + H*A = (2*h) • (1:R)) :
    τ (A * (H*G + G*H)) = 2*h * τ G := by
  have h₁ := congrArg (fun X : R => τ (X * G)) ha
  simp only [add_mul, map_add, smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at h₁
  rw [mul_add, map_add, ← mul_assoc, ← mul_assoc, cyc (A*G) H, ← mul_assoc]
  exact h₁

include cyc in
theorem recover_mixed (P A B H G : R) (h g c t : ℝ) (ht : t ≠ 0)
    (hA : A*H + H*A = (2*h) • (1:R)) (hB : B*G + G*B = (2*g) • (1:R))
    (hT : A+B = c • (1:R) + t • P) :
    τ (P*(H*G + G*H)) = (2*h*τ G + 2*g*τ H - 2*c*τ (H*G)) / t := by
  have he : τ ((A+B)*(H*G + G*H)) = 2*h*τ G + 2*g*τ H := by
    rw [add_mul, map_add, trace_anticommutator τ cyc A H G h hA,
      add_comm (H*G), trace_anticommutator τ cyc B G H g hB]
  rw [hT, add_mul, map_add, smul_mul_assoc, one_mul, map_smul,
    smul_mul_assoc, map_smul] at he
  rw [map_add τ (H*G) (G*H), cyc G H, smul_eq_mul, smul_eq_mul] at he
  rw [eq_div_iff ht]
  linarith

theorem pair_relation (S U : R) (a b : ℝ) (hS : S * S = 1) (hU : U * U = 1) :
    (a • S + b • U) * (a • S - b • U) + (a • S - b • U) * (a • S + b • U) =
      (2 * (a^2-b^2)) • (1:R) ∧
    (a • S - b • U)^2 = (2 * (a^2+b^2)) • (1:R) - (a • S + b • U)^2 := by
  simp only [sq, add_mul, sub_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, hS, hU]
  constructor <;> module

include cyc in
theorem offdiag_trace (Y X : R) (x : ℝ) (hx : x ≠ 0) (h : Y*X-X*Y = x • X) :
    τ X = 0 := by
  have he := congrArg τ h
  rw [map_sub, cyc Y X, sub_self, map_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hx

include cyc in
theorem trace_selection {ι : Type*} (eig : ι → ℝ)
    (inj : Function.Injective eig)
    (gaps : ∀ a b c d, a ≠ b → eig a - eig b = eig c - eig d → a = c ∧ b = d)
    (Y : R) (P : ι → ι → R)
    (comm : ∀ a b, Y*P a b - P a b*Y = (eig b - eig a) • P a b)
    (a b k l : ι) (nonzero : τ (P a b * P k l) ≠ 0) :
    (a = b ∧ k = l) ∨ (a = l ∧ b = k) := by
  have he : eig b - eig a = eig k - eig l := by
    by_contra ne
    apply nonzero
    apply offdiag_trace τ cyc Y _ ((eig b - eig a) - (eig k - eig l)) (sub_ne_zero.mpr ne)
    calc
      _ = (Y * P a b - P a b * Y) * P k l + P a b * (Y * P k l - P k l * Y) := by
        noncomm_ring
      _ = _ := by rw [comm, comm, smul_mul_assoc, mul_smul_comm]; module
  by_cases hb : b = a
  · rw [hb, sub_self] at he
    exact Or.inl ⟨hb.symm, inj (sub_eq_zero.mp he.symm)⟩
  exact Or.inr (gaps b a k l hb he).symm

end Traces
end SynchronousBinary.Tsirelson.Word
