import SynchronousBinary.Tsirelson.EmbeddingFactor
import SynchronousBinary.Tsirelson.LocalCycle

/-! The localized cycle implication suffices for Theorem 1.2.
Every use of the five-projection hypothesis here is on the same factor
as the conclusion of the local cycle comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

namespace SynchronousBinary.Tsirelson
open VonNeumannProjection VonNeumannFactor
open scoped ComplexOrder

/-- The implication needed from the restricted five-projection argument
in §§7–16, for a single finite factor at a time. -/
def FactorFiveCycle : Prop :=
  ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) (ν : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    IsFactor N → ν 1 = 1 → (∀ a b, ν (a*b) = ν (b*a)) →
    (∀ a, ν (star a*a)=0 → a=0) → NormalOnPositive N ν → NormalOnProjections N ν →
    AmplificationTest ν 5 → LocalC ν.toLinearMap

theorem factor_tests_of_factor_cycle (h : FactorFiveCycle) : FactorFiveTests := by
  intro K hK hI hC N ν hN hu ht hf hn hp ha
  exact LocalCycle.test N ν hu ht (h N ν hN hu ht hf hn hp ha)

/-- The local form of Theorem 1.2 from the restricted cycle implication. -/
theorem theorem_1_2_of_factor_cycle {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0)
    (hn : NormalOnPositive M τ) (hsep : SeparablePredual M.toStarSubalgebra)
    (h : FactorFiveCycle) : ConnesEmbeddable τ ↔ PairwiseAmplificationTest τ 5 :=
  theorem_1_2_of_factor_tests M τ hτ htr hf hn hsep (factor_tests_of_factor_cycle h)

end SynchronousBinary.Tsirelson

