import SynchronousBinary.Six.Pencils.SixPencilCompression
import SynchronousBinary.Six.Pencils.SixSpectralCopy

/-! Marking one occurrence in a traced noncommutative power. As a consequence, if a
pencil coordinate is a polynomial in one direction in the source, it is that same
polynomial in the corresponding direction of every faithful realization. -/
noncomputable section
namespace SynchronousBinary.Six
open Polynomial
open scoped Polynomial
variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

private theorem marked_coeff_aux (τ : A →ₗ[ℝ] ℝ) (htr : ∀ a b, τ (a*b) = τ (b*a))
    (d c : A) (n k : ℕ) :
    τ (((linearP d c ^ (n+1)).coeff 1) * d^k) = (n+1 : ℕ) • τ (c*d^(n+k)) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    let L := linearP d c
    have hz : (L^(n+1)).coeff 0 = d^(n+1) := by
      change constantCoeff (L^(n+1)) = _
      rw [map_pow]
      exact congrArg (· ^ (n+1)) (linearP_zero d c)
    have he : τ (d^(n+1)*c*d^k) = τ (c*d^(n+1+k)) := by
      rw [mul_assoc, htr, mul_assoc, ← pow_add, Nat.add_comm k]
    change τ (((L^(n+1+1)).coeff 1)*d^k) = _
    rw [pow_succ L (n+1), mul_coeff_one, hz, show L.coeff 1 = c from linearP_one _ _,
      show L.coeff 0 = d from linearP_zero _ _, add_mul, map_add, he,
      mul_assoc, ← pow_succ', ih, Nat.add_right_comm n 1 k, Nat.add_assoc n k 1,
      succ_nsmul, add_comm]
    simp only [succ_nsmul]

/-- The first marked moments follow just from equality of all powers of the pencil. -/
theorem marked_moments {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ}
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) (hσ : ∀ a b, σ (a*b) = σ (b*a))
    {d c : A} {d' c' : B} (h : ∀ s : ℝ, SameMoments τ σ (d + s • c) (d' + s • c')) (n : ℕ) :
    τ (c*d^n) = σ (c'*d'^n) := by
  have he := trace_coeff_eq (p := linearP d c ^ (n+1)) (q := linearP d' c' ^ (n+1))
    (S := Set.univ) Set.infinite_univ (fun s _ => by simpa using h s (n+1)) 1
  have ha := marked_coeff_aux τ hτ d c n 0
  have hb := marked_coeff_aux σ hσ d' c' n 0
  simp only [pow_zero, mul_one, Nat.add_zero, nsmul_eq_mul] at ha hb
  rw [ha, hb] at he
  exact mul_left_cancel₀ (by positivity) he

theorem marked_polynomial {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ}
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) (hσ : ∀ a b, σ (a*b) = σ (b*a))
    {d c : A} {d' c' : B} (h : ∀ s : ℝ, SameMoments τ σ (d + s • c) (d' + s • c')) (p : ℝ[X]) :
    τ (c * aeval d p) = σ (c' * aeval d' p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial n r => simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, map_smul, marked_moments hτ hσ h]

/-- Faithful recovery of a pencil coordinate, without assuming the target
coordinates commute. Only the source coordinate is assumed to equal `p(d)`. -/
theorem recover_polynomial_coordinate [StarRing B] [StarModule ℝ B]
    {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (hσ : ∀ a b, σ (a*b) = σ (b*a)) (hf : FaithfulSquares σ)
    {d c : A} {d' c' : B} (hd' : IsSelfAdjoint d') (hc' : IsSelfAdjoint c')
    (h : ∀ s : ℝ, SameMoments τ σ (d + s • c) (d' + s • c'))
    (hc : τ (c^2) = σ (c'^2)) (p : ℝ[X]) (hp : aeval d p = c) : aeval d' p = c' := by
  have hm : SameMoments τ σ d d' := by simpa using h 0
  have hpp := hm.polynomial (p ^ 2)
  have hcp := marked_polynomial hτ hσ h p
  simp only [map_pow, hp] at hpp
  rw [hp, ← sq] at hcp
  apply sub_eq_zero.mp
  apply hf _ ((selfAdjoint_aeval_real hd' p).sub hc')
  rw [sq, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, ← sq, ← sq, hσ (aeval d' p) c']
  linarith

end SynchronousBinary.Six
