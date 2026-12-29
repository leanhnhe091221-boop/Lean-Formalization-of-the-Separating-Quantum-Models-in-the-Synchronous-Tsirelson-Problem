import SynchronousBinary.Tsirelson.RecoveryGNS
import SynchronousBinary.Tsirelson.RecoveryScore

/-! Proposition 6.1 and Corollary 6.2 from Theorem 5.1. The source trace
need not initially be faithful, by the trace-preserving GNS reduction. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open scoped ComplexOrder
open Recovery
set_option autoImplicit false

/-- The conclusion of Theorem 5.1, with the same finite normal sources
and matrix tracial quotients as in the cycle comparison. -/
def PairComparison : Prop :=
  ∀ t : ℝ, 0 < t →
    ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (M : VonNeumannAlgebra K) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ),
      τ 1 = 1 → (∀ a b, τ (a*b)=τ (b*a)) → (∀ a, τ (star a*a) = 0 → a = 0) →
      VonNeumannProjection.NormalOnPositive M τ →
      (∀ V, star V * V = (1 : M.toStarSubalgebra) → V * star V = 1) →
      Split.PairTransfers τ.toLinearMap t

/-- Section 6 up to equation (6.4), including the first limit. -/
theorem first_limit_of_pair_comparison (H : PairComparison) : FirstLimitTransfer := by
  apply first_transfer_of_matches
  intro n _ S δ hp hl t hpos
  exact matches_of_pair_transfer S δ t hp (hl.trans (by norm_num : (1:ℝ)/2 < 1)).le
    (pair_transfer_of_normal t (H t hpos) S.τ S.normalized S.cyclic)

/-- Proposition 6.1 from the score comparison of Theorem 5.1. -/
theorem povm_of_pair_comparison (H : PairComparison) : POVMTransfer :=
  povm_transfer_of_first_limit (first_limit_of_pair_comparison H)

/-- Corollary 6.2 from the score comparison of Theorem 5.1. -/
theorem all_E_of_pair_comparison (H : PairComparison) (n : ℕ) (hn : 0 < n) : E n :=
  all_E_of_povm_transfer (povm_of_pair_comparison H) n hn

end SynchronousBinary.Tsirelson
