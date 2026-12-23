import SynchronousBinary.Shared.Analysis.LambdaMatrixObstruction
import SynchronousBinary.Reference.Construction.ReferenceConstructionApproximationReduction
import SynchronousBinary.Shared.Analysis.UnitaryQuotientEmbedding

/-! The actual numbered solution group has nontrivial J but uniformly approximately trivial J. -/

namespace SynchronousBinary.Construction

open MatrixAnalysis Filter

theorem lambda_approximately_trivial : LambdaApproximatelyTrivial := by
  apply (approximatelyTrivial_iff_hyperfilter_killed _ _ lambda_rawRelationSet_finite).mpr
  intro dims hd φ
  apply unitaryQuotientEmbedding_injective dims (hyperfilter ℕ)
  have h := lambda_matrix_J_eq_one dims hd (hyperfilter ℕ) Nat.hyperfilter_le_atTop
    ((unitaryQuotientEmbedding dims (hyperfilter ℕ)).comp φ)
  change (unitaryQuotientEmbedding dims (hyperfilter ℕ)) (φ Lambda.JElement) =
    (unitaryQuotientEmbedding dims (hyperfilter ℕ)) 1
  exact h.trans (map_one (unitaryQuotientEmbedding dims (hyperfilter ℕ))).symm

theorem sigma_approximately_trivial : SigmaApproximatelyTrivial :=
  sigmaApproximatelyTrivial_of_lambda lambda_approximately_trivial

theorem sigma_nontrivial_and_approximation_bound :
    J_sigma ≠ 1 ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (d : ℕ), 0 < d →
        ∀ f : MatrixAssignment (SolutionGroup.Generator (Fin 1889684)) d,
          IsApproxRepresentation (SolutionGroup.relators numberedSystem) δ f →
            unitaryLength (f (FreeGroup.of none)) < η :=
  sigmaApproximation_conclusion_of_lambda lambda_approximately_trivial

theorem sigma_matrix_uniform_obstruction :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ), 0 < d →
      ∀ f : MatrixAssignment (SolutionGroup.Generator (Fin 1889684)) d,
        IsApproxRepresentation (SolutionGroup.relators numberedSystem) δ f →
          f (FreeGroup.of none) ≠ -1 :=
  approximatelyTrivial_no_neg_one _ _ sigma_approximately_trivial

end SynchronousBinary.Construction
