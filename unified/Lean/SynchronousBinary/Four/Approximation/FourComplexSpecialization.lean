import SynchronousBinary.Shared.Analysis.RationalComplexMatrixRank
import SynchronousBinary.Four.Approximation.FourPolynomialGrowth
import Mathlib.Analysis.Complex.Basic

/-! Equal-weight specialization in the same complex quadratic algebra,
including the paper's zero-diagonal convention for the six real weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded

theorem degreeQuotient_complex_scalar_extension (c : Fin 4 → Fin 4 → ℚ) (k : ℕ) :
    Module.finrank ℂ (DegreeQuotient (fun i j => algebraMap ℚ ℂ (c i j)) k) =
      Module.finrank ℚ (DegreeQuotient c k) := by
  by_cases hk : k < 2
  · rw [degreeQuotient_low_degree _ k hk, degreeQuotient_low_degree _ k hk]
  · have he : k = (k-2)+2 := by omega
    rw [he, degreeQuotient_finrank, degreeQuotient_finrank,
      ← relationMatrix_map (algebraMap ℚ ℂ), rational_complex_matrix_rank]

theorem universalDegree_complex_specialization {σ : Type*}
    (c : Fin 4 → Fin 4 → MvPolynomial σ ℚ) (a : σ → ℂ)
    (ha : AlgebraicIndependent ℚ a) (v : σ → ℚ) (k : ℕ) :
    Module.finrank ℂ (universalDegree (fun i j => MvPolynomial.aeval a (c i j)) k) ≤
      Module.finrank ℂ (universalDegree
        (fun i j => algebraMap ℚ ℂ (MvPolynomial.eval v (c i j))) k) := by
  rw [← degreeQuotient_finrank_universal, ← degreeQuotient_finrank_universal,
    degreeQuotient_complex_scalar_extension]
  exact degreeQuotient_specialization c a ha v k

theorem commutatorRelation_eq_of_offDiagonal {K : Type*} [Field K]
    (c d : Fin 4 → Fin 4 → K) (h : ∀ i j, i ≠ j → c i j = d i j)
    (u v : List (Fin 4)) (i : Fin 4) :
    commutatorRelation c u v i = commutatorRelation d u v i := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp only [sub_self, smul_zero]
  · rw [h i j hij]

theorem universalDegree_finrank_eq_of_offDiagonal {K : Type*} [Field K]
    (c d : Fin 4 → Fin 4 → K) (h : ∀ i j, i ≠ j → c i j = d i j) (k : ℕ) :
    Module.finrank K (universalDegree c k) =
      Module.finrank K (universalDegree d k) := by
  have hc : commutatorRelation c = commutatorRelation d := by
    funext u v i
    exact commutatorRelation_eq_of_offDiagonal c d h u v i
  have hr : relationSpace c k = relationSpace d k := by
    unfold relationSpace
    rw [hc]
  have hd : degreeRelations c k = degreeRelations d k := by
    simp only [degreeRelations, hr]
  rw [← degreeQuotient_finrank_universal, ← degreeQuotient_finrank_universal]
  change Module.finrank K (_ ⧸ degreeRelations c k) =
    Module.finrank K (_ ⧸ degreeRelations d k)
  rw [hd]

/-- The exact comparison in the paper: both dimensions are over ℂ, the
six parameters are real and algebraically independent over ℚ, and the
coefficient matrices have zero diagonal. -/
theorem real_six_weights_equal_specialization (a : Fin 6 → ℝ)
    (ha : AlgebraicIndependent ℚ a) (k : ℕ) :
    Module.finrank ℂ (universalDegree (sixWeights (fun e => (a e : ℂ))) k) ≤
      Module.finrank ℂ (universalDegree (sixWeights (fun _ : Fin 6 => (1 : ℂ))) k) := by
  have haC : AlgebraicIndependent ℚ (fun e => (a e : ℂ)) :=
    ha.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (algebraMap ℝ ℂ).injective
  have h := universalDegree_complex_specialization sixCoefficients
    (fun e => (a e : ℂ)) haC (fun _ => 1) k
  have hleft := universalDegree_finrank_eq_of_offDiagonal
    (fun i j => MvPolynomial.aeval (fun e => (a e : ℂ)) (sixCoefficients i j))
    (sixWeights (fun e => (a e : ℂ))) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [sixCoefficients, sixWeights]) k
  have hright := universalDegree_finrank_eq_of_offDiagonal
    (fun i j => algebraMap ℚ ℂ (MvPolynomial.eval (fun _ => 1) (sixCoefficients i j)))
    (sixWeights (fun _ : Fin 6 => (1 : ℂ))) (by
      intro i j hij
      rw [sixCoefficients_specialize]
      fin_cases i <;> fin_cases j <;> simp_all [sixWeights]) k
  rwa [hleft, hright] at h

end SynchronousBinary.FourGraded
