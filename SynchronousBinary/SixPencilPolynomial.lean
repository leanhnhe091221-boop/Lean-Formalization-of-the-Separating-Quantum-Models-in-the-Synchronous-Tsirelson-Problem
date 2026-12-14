import Mathlib.Data.Real.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! Scalar specialization and coefficient extraction for operator-valued pencils.
The parameter is central; the coefficient algebra need not be commutative.
In particular, none of the arguments below commute two operator coefficients. -/
noncomputable section
namespace SynchronousBinary.Six
open Polynomial
open scoped Polynomial

section
variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

/-- The moment formulation of equality of laws of bounded self-adjoint operators. -/
def SameMoments (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (x : A) (y : B) : Prop :=
  ∀ n : ℕ, τ (x ^ n) = σ (y ^ n)

theorem SameMoments.polynomial {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {x : A} {y : B}
    (h : SameMoments τ σ x y) (p : ℝ[X]) : τ (aeval x p) = σ (aeval y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r => simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, h n]

/-- Evaluate an operator-coefficient polynomial at a real parameter. -/
def atReal (s : ℝ) : A[X] →ₐ[ℝ] A where
  __ := eval₂RingHom' (RingHom.id A) (algebraMap ℝ A s) (fun a => (Algebra.commutes s a).symm)
  commutes' r := by
    change eval₂ _ _ (C (algebraMap ℝ A r)) = _
    simp

@[simp] theorem atReal_C (s : ℝ) (a : A) : atReal s (C a) = a := by
  change eval₂ (RingHom.id A) _ (C a) = a
  simp

@[simp] theorem atReal_X (s : ℝ) : atReal s (X : A[X]) = algebraMap ℝ A s := by
  change eval₂ (RingHom.id A) _ X = _
  simp

/-- Apply a real linear functional coefficientwise (it need not preserve products). -/
def tracePoly (τ : A →ₗ[ℝ] ℝ) (p : A[X]) : ℝ[X] :=
  ⟨⟨Finsupp.mapRange τ τ.map_zero p.toFinsupp.coeff⟩⟩

@[simp] theorem tracePoly_coeff (τ : A →ₗ[ℝ] ℝ) (p : A[X]) (n : ℕ) :
    (tracePoly τ p).coeff n = τ (p.coeff n) := rfl

theorem tracePoly_eval (τ : A →ₗ[ℝ] ℝ) (p : A[X]) (s : ℝ) :
    (tracePoly τ p).eval s = τ (atReal s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have ha : tracePoly τ (p+q) = tracePoly τ p + tracePoly τ q := by ext; simp
    rw [ha, eval_add, hp, hq, map_add, map_add]
  | monomial n a =>
    have hm : tracePoly τ (monomial n a) = monomial n (τ a) := by
      ext k
      by_cases hk : n = k <;> simp [coeff_monomial, hk]
    rw [hm, eval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, atReal_C, atReal_X,
      ← map_pow, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
      mul_comm]

/-- Matching all evaluations on infinitely many real parameters identifies each traced
coefficient, even when the two polynomials live in different algebras. -/
theorem trace_coeff_eq {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {p : A[X]} {q : B[X]} {S : Set ℝ}
    (hS : S.Infinite) (h : ∀ s ∈ S, τ (atReal s p) = σ (atReal s q)) (n : ℕ) :
    τ (p.coeff n) = σ (q.coeff n) := by
  have he := (tracePoly τ p).eq_of_infinite_eval_eq (tracePoly σ q) (hS.mono (fun s hs => by
    simpa only [Set.mem_ofPred_eq, tracePoly_eval] using h s hs))
  exact congrArg (fun f : ℝ[X] => f.coeff n) he

/-- Transfer of *polynomial* tests to operator-coefficient polynomials in a parameter. -/
theorem sameMoments_coeff_aeval {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {p : A[X]} {q : B[X]}
    (h : ∀ s : ℝ, SameMoments τ σ (atReal s p) (atReal s q)) (f : ℝ[X]) (n : ℕ) :
    τ ((aeval p f).coeff n) = σ ((aeval q f).coeff n) := by
  apply trace_coeff_eq (S := Set.univ) Set.infinite_univ
  intro s _
  simpa only [Polynomial.aeval_algHom_apply] using (h s).polynomial f

end
end SynchronousBinary.Six
