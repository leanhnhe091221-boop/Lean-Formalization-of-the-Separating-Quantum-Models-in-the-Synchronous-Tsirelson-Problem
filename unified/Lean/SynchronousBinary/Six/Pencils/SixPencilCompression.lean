import SynchronousBinary.Six.Pencils.SixPencilPolynomial
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! A finite-polynomial way of taking the double-pole coefficient in the
reconstruction argument. If `p(D)` selects the λ-eigenspace, the coefficient of
`t` in `p(D+tC)(D+tC-λ)p(D+tC)` is `p(D) C p(D)`. Thus its squared trace
moment (the trace of its square, not the square of its trace) is a pencil invariant.
This avoids differentiating the logarithm in an operator algebra. -/
noncomputable section
namespace SynchronousBinary.Six
open Polynomial
open scoped Polynomial

variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

def linearP (d c : A) : A[X] := C d + monomial 1 c

@[simp] theorem atReal_linearP (s : ℝ) (d c : A) : atReal s (linearP d c) = d + s • c := by
  simp [linearP, ← C_mul_X_pow_eq_monomial, Algebra.algebraMap_eq_smul_one]

omit [Algebra ℝ A] in
@[simp] theorem linearP_zero (d c : A) : (linearP d c).coeff 0 = d := by
  simp [linearP, coeff_monomial]

omit [Algebra ℝ A] in
@[simp] theorem linearP_one (d c : A) : (linearP d c).coeff 1 = c := by
  simp [linearP]

private theorem atReal_zero (p : A[X]) : atReal 0 p = p.coeff 0 := by
  change p.eval₂ (RingHom.id A) (algebraMap ℝ A 0) = _
  rw [map_zero, eval₂_at_zero, RingHom.id_apply]

@[simp] theorem coeff_aeval_zero (x : A[X]) (p : ℝ[X]) :
    (aeval x p).coeff 0 = aeval (x.coeff 0) p := by
  rw [← atReal_zero, ← aeval_algHom_apply, atReal_zero]

private def poleTest (p : ℝ[X]) (l : ℝ) : ℝ[X] := (p * (X - C l) * p) ^ 2

omit [Algebra ℝ A] in
private theorem coeff_sq_two (q : A[X]) (hq : q.coeff 0 = 0) :
    (q^2).coeff 2 = (q.coeff 1)^2 := by
  rw [sq, coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change q.coeff 0 * q.coeff 2 + q.coeff 1 * q.coeff 1 + q.coeff 2 * q.coeff 0 = _
  simp [hq, sq]

theorem poleTest_coefficient (d c : A) (l : ℝ) (p : ℝ[X])
    (hl : aeval d p * (d - algebraMap ℝ A l) = 0)
    (hr : (d - algebraMap ℝ A l) * aeval d p = 0) :
    (aeval (linearP d c) (poleTest p l)).coeff 2 = (aeval d p * c * aeval d p)^2 := by
  let L := linearP d c
  let P := aeval L p
  let G := L - C (algebraMap ℝ A l)
  have hP : P.coeff 0 = aeval d p := by simp [P, L]
  have hG : G.coeff 0 = d - algebraMap ℝ A l := by simp [G, L]
  have hG1 : G.coeff 1 = c := by simp [G, L]
  have h0 : (P * G * P).coeff 0 = 0 := by simp only [mul_coeff_zero, hP, hG, hl, zero_mul]
  have h1 : (P * G * P).coeff 1 = aeval d p * c * aeval d p := by
    rw [mul_coeff_one, mul_coeff_zero, mul_coeff_one, hP, hG, hG1, hl, zero_mul, zero_add, add_mul,
      mul_assoc (P.coeff 1), hr, mul_zero, add_zero]
  change (aeval L (poleTest p l)).coeff 2 = _
  unfold poleTest
  simp only [map_pow, map_mul, map_sub, aeval_X, aeval_C]
  change ((P * G * P)^2).coeff 2 = _
  rw [coeff_sq_two _ h0, h1]

/-- Same laws of a line of a pencil imply the same quadratic trace in a selected
spectral block. The hypotheses about the selector are algebraic identities,
not assumptions that either trace is multiplicative. -/
theorem same_compressed_square {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {d c : A} {d' c' : B}
    (h : ∀ s : ℝ, SameMoments τ σ (d + s • c) (d' + s • c')) (l : ℝ) (p : ℝ[X])
    (hl : aeval d p * (d - algebraMap ℝ A l) = 0) (hr : (d - algebraMap ℝ A l) * aeval d p = 0)
    (hl' : aeval d' p * (d' - algebraMap ℝ B l) = 0)
    (hr' : (d' - algebraMap ℝ B l) * aeval d' p = 0) :
    τ ((aeval d p * c * aeval d p)^2) = σ ((aeval d' p * c' * aeval d' p)^2) := by
  have he := sameMoments_coeff_aeval (p := linearP d c) (q := linearP d' c')
    (fun s => by simpa only [atReal_linearP] using h s) (poleTest p l) 2
  rwa [poleTest_coefficient _ _ _ _ hl hr, poleTest_coefficient _ _ _ _ hl' hr'] at he

end SynchronousBinary.Six
