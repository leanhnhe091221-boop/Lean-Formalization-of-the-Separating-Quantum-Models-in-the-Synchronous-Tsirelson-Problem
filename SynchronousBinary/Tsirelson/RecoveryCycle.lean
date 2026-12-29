import SynchronousBinary.Tsirelson.RecoveryTransfer
import SynchronousBinary.Tsirelson.SplitPair
import SynchronousBinary.Tsirelson.Cycle
import SynchronousBinary.EightQuestionSeparation

/-! The part of the cycle reduction depending on spectral splitting.
Only the transfer assertion in Lemma 5.2 for the one pentagonal frame
is used as an input. Failure for the doubled score follows unconditionally
from the verified finite obstruction. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder
set_option autoImplicit false

def QuadraticTransfer {I : Type} [Fintype I] (W : Matrix I I ℝ) : Prop :=
  ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : VonNeumannAlgebra K) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 → (∀ a b, τ (a*b)=τ (b*a)) → (∀ a, τ (star a*a) = 0 → a = 0) →
    VonNeumannProjection.NormalOnPositive M τ →
    (∀ V, star V * V = (1 : M.toStarSubalgebra) → V * star V = 1) →
    Split.Transfer τ.toLinearMap W

def SplitPentagon := Split.S Split.Cycle.M 1 Split.Cycle.x Split.Cycle.y

/-- The transfer assertion in Lemma 5.2 specialized to the matrix of §5.2. -/
def PentagonSplitting : Prop :=
  QuadraticTransfer Split.Cycle.M → QuadraticTransfer SplitPentagon

theorem shifted_cycle_of_C (h : C) : QuadraticTransfer Split.Cycle.M := by
  intro K _ _ _ M τ hn ht hf hno hfin
  exact Split.Cycle.cycle_transfer ht (h M τ hn ht hf hno hfin)

theorem comparison_of_doubled (h : QuadraticTransfer SplitPentagon) : PairComparison := by
  intro t hp K _ _ _ M τ hn ht hf hno hfin
  exact Split.Cycle.pair_transfer ht (h M τ hn ht hf hno hfin) hp

/-- Theorem 5.1 using just the transfer step in Lemma 5.2. -/
theorem comparison_of_cycle (hs : PentagonSplitting) (h : C) : PairComparison :=
  comparison_of_doubled (hs (shifted_cycle_of_C h))

/-- The right implication of Theorem 1.4, conditional on the one
specialization of the transfer step of Lemma 5.2. -/
theorem all_E_of_cycle (hs : PentagonSplitting) (h : C) (n : ℕ) (hn : 0 < n) : E n :=
  all_E_of_pair_comparison (comparison_of_cycle hs h) n hn

theorem not_pair_comparison : ¬ PairComparison := by
  intro h
  obtain ⟨M,hm,hn⟩ := exists_eight_nonapproximable_normal_moments
  exact hn (all_E_of_pair_comparison h 8 (by decide) M hm)

theorem not_doubled_comparison : ¬ QuadraticTransfer SplitPentagon :=
  fun h => not_pair_comparison (comparison_of_doubled h)

theorem not_cycle_of_splitting (hs : PentagonSplitting) : ¬ C :=
  fun h => not_pair_comparison (comparison_of_cycle hs h)

end SynchronousBinary.Tsirelson
