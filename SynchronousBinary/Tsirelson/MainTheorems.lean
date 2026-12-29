import SynchronousBinary.Tsirelson.MainReduction
import SynchronousBinary.Tsirelson.ContrastComplete
import SynchronousBinary.Tsirelson.EmbeddingConclusion

/-! The five-question threshold, the embedding test and both separation results.
The implication from five questions to the five-cycle uses the actual factor
transfer argument. No spectral assumption on sums of two operators is needed. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted
open scoped ComplexOrder

theorem factor_five_tests : FactorFiveTests :=
  factor_tests_of_chain_response (Response.Phys.chain_response Threshold.Physical.physical_input_five)

theorem not_E_five : ¬ E 5 :=
  no_five_of_factor_tests factor_five_tests

theorem theorem_1_1 : Dichotomy :=
  dichotomy_iff_not_E_five.mpr not_E_five

theorem theorem_1_2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : VonNeumannProjection.NormalOnPositive N τ) (hsep : SeparablePredual N.toStarSubalgebra) :
    ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 :=
  theorem_1_2_of_factor_tests N τ hτ htr hf hn hsep factor_five_tests

theorem theorem_1_4 :
    (E 5 → PentagonInfima) ∧ (PentagonInfima → ∀ n : ℕ, 1 ≤ n → E n) :=
  ⟨fun h => cycle_infima_iff.mp (cycle_of_E_five h), corollary_6_2⟩

theorem corollary_1_5 :
    RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  ⟨rational_separation_iff.mpr not_E_five, five_gap_iff.mpr not_C⟩

end SynchronousBinary.Tsirelson
