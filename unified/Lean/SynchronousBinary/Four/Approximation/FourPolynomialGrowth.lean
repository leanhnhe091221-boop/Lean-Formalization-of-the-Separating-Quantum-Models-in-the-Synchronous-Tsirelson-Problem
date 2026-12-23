import SynchronousBinary.Four.Approximation.FourCentralGrowth
import SynchronousBinary.Four.Approximation.FourWeightDefinitions
import Mathlib.Tactic.FinCases

/-! Polynomial growth of the actual word filtration at generic stationary weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded

theorem stationary_filtration_polynomial_bound {L A σ : Type*}
    [Field L] [Ring A] [Algebra L A] [Algebra ℚ L]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (c : Fin 4 → Fin 4 → MvPolynomial σ ℚ) (a : σ → L)
    (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j, MvPolynomial.aeval a (c i j) • P j))
    (v : σ → ℚ) (hv : ∀ i j, MvPolynomial.eval v (c i j)=1) (n : ℕ) :
    Module.finrank L (FourWordSpan.wordSpace (K := L) P n) ≤ 8*(n+1)^4 := by
  have h := stationary_filtration_specialization P hP c a ha hc v n
  have he : (fun i j => MvPolynomial.eval v (c i j)) = equalCoefficients ℚ :=
    funext fun i => funext fun j => hv i j
  rw [he] at h
  apply h.trans
  calc
    1 + ∑ j ∈ Finset.range n, Module.finrank ℚ (DegreeQuotient (equalCoefficients ℚ) (j+1))
      ≤ 1 + ∑ _j ∈ Finset.range n, 8*(n+1)^3 := by
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro j hj
        apply (equalWeight_degree_polynomial_bound (K := ℚ) (j+1)).trans
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by have := Finset.mem_range.mp hj; omega) 3
    _ = 1+n*(8*(n+1)^3) := by simp
    _ ≤ 8*(n+1)^4 := by ring_nf; omega

theorem sixCoefficients_specialize (i j : Fin 4) :
    MvPolynomial.eval (fun _ : Fin 6 => (1 : ℚ)) (sixCoefficients i j)=1 := by
  fin_cases i <;> fin_cases j <;> simp [sixCoefficients]

theorem sixCoefficients_symmetric (i j : Fin 4) :
    sixCoefficients i j = sixCoefficients j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem sixCoefficients_diagonal (i : Fin 4) : sixCoefficients i i = 1 := by
  fin_cases i <;> rfl

theorem generic_stationary_polynomial_growth {L A : Type*}
    [Field L] [Ring A] [Algebra L A] [Algebra ℚ L]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (a : Fin 6 → L) (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j, MvPolynomial.aeval a (sixCoefficients i j) • P j))
    (n : ℕ) :
    Module.finrank L (FourWordSpan.wordSpace (K := L) P n) ≤ 8*(n+1)^4 :=
  stationary_filtration_polynomial_bound P hP sixCoefficients a ha hc
    (fun _ => 1) sixCoefficients_specialize n

end SynchronousBinary.FourGraded
