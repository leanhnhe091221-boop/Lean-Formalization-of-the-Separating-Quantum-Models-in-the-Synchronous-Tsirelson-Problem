import SynchronousBinary.Four.Approximation.FourSubexponential
import SynchronousBinary.Four.Approximation.FourStationarity
import Mathlib.Algebra.Star.StarProjection

/-! From the paper's real stationary weights to the complex word-growth limit. -/
noncomputable section
namespace SynchronousBinary.FourGraded
open Filter Topology

theorem sixCoefficients_aeval {L : Type*} [Field L] [Algebra ℚ L]
    (a : Fin 6 → L) (i j : Fin 4) :
    MvPolynomial.aeval a (sixCoefficients i j) =
      sixWeights a i j + if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sixCoefficients,sixWeights]

theorem sixCoefficients_weighted_sum {L A : Type*} [Field L] [Ring A] [Algebra L A]
    [Algebra ℚ L] (a : Fin 6 → L) (P : Fin 4 → A) (i : Fin 4) :
    (∑ j, MvPolynomial.aeval a (sixCoefficients i j) • P j) =
      (∑ j, sixWeights a i j • P j) + P i := by
  simp [sixCoefficients_aeval,add_smul,Finset.sum_add_distrib,ite_smul]

theorem sixWeights_complex_smul {A : Type*} [CStarAlgebra A]
    (a : Fin 6 → ℝ) (i j : Fin 4) (x : A) :
    sixWeights (fun e => (a e : ℂ)) i j • x = sixWeights a i j • x := by
  fin_cases i <;> fin_cases j <;> simp [sixWeights]

theorem real_stationary_subexponential_growth {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j, sixWeights a i j • P j)) :
    Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^((1 : ℝ)/n))
      atTop (𝓝 1) := by
  have haC : AlgebraicIndependent ℚ (fun e => (a e : ℂ)) :=
    ha.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (algebraMap ℝ ℂ).injective
  apply generic_stationary_subexponential_growth P (fun i => (hP i).isIdempotentElem)
    (fun e => (a e : ℂ)) haC
  intro i
  rw [sixCoefficients_weighted_sum]
  simp only [sixWeights_complex_smul]
  exact (hc i).add_right (Commute.refl _)

/-- All four local unitary maximality conditions imply the growth hypothesis
used in the analytic approximation step. Existence of such a generic maximum
is a separate compactness/separation statement. -/
theorem generic_unitary_maximum_subexponential_growth {A : Type*}
    [CStarAlgebra A] [Nontrivial A]
    (τ : A →L[ℝ] ℝ) (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (hfaith : ∀ x : A, τ (star x*x)=0 → x=0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hmax : ∀ i (u : unitary A),
      τ ((u : A)*P i*star (u : A)*(∑ j, sixWeights a i j • P j)) ≤
        τ (P i*(∑ j, sixWeights a i j • P j))) :
    Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^((1 : ℝ)/n))
      atTop (𝓝 1) := by
  apply real_stationary_subexponential_growth P hP a ha
  intro i
  apply FourStationarity.commute_of_unitary_maximum τ htr hfaith (P i)
    (∑ j, sixWeights a i j • P j) (hP i).isSelfAdjoint _ (hmax i)
  exact isSelfAdjoint_sum _ fun j _ => (IsSelfAdjoint.all _).smul (hP j).isSelfAdjoint

end SynchronousBinary.FourGraded
