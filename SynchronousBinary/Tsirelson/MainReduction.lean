import SynchronousBinary.Tsirelson.PentagonalFinal
import SynchronousBinary.Tsirelson.ContrastLocal
import SynchronousBinary.Tsirelson.ContrastChain
import SynchronousBinary.Tsirelson.WeightedHornDiffuse

/-! Assembly of the implications in §§1 and 17 from the two physical comparisons.
The finite-factor Horn theorem only occurs in the last, independent corollary. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted
open scoped ComplexOrder

theorem factor_tests_of_local (p : Threshold.Physical.PhysicalInputFive)
    (h : Response.Phys.LocalComparisons) : FactorFiveTests :=
  factor_tests_of_chain_response
    (Response.Phys.chain_of_anchors (Response.Phys.anchors_of_local p h))

theorem introduction_of_local (p : Threshold.Physical.PhysicalInputFive)
    (h : Response.Phys.LocalComparisons) :
    Dichotomy ∧ (E 5 → PentagonInfima) ∧ (PentagonInfima → ∀ n : ℕ, 1 ≤ n → E n) ∧
    RationalSeparation ∧ FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  introduction_of_factor_tests (factor_tests_of_local p h)

theorem theorem_1_2_of_local (p : Threshold.Physical.PhysicalInputFive)
    (h : Response.Phys.LocalComparisons)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : VonNeumannProjection.NormalOnPositive N τ) (hsep : SeparablePredual N.toStarSubalgebra) :
    ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 :=
  theorem_1_2_of_factor_tests N τ hτ htr hf hn hsep (factor_tests_of_local p h)

theorem corollary_18_1_of_horn (h : Weighted.DiffuseHorn)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (SameInfima (cycleObjective w) ↔ n = 3 ∨ Even n) ∧
    (n ≠ 3 → Odd n → FiniteInfimumGap (cycleObjective w)) :=
  cycle_infima_of_diffuse_horn h not_C hn w hw

end SynchronousBinary.Tsirelson
