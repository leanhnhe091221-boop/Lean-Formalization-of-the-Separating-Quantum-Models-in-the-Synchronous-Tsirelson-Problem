import SynchronousBinary.Tsirelson.SplitAssembly
import SynchronousBinary.Tsirelson.Consequences
import SynchronousBinary.Tsirelson.SpectralInfima

/-! The five-cycle obstruction and its weighted consequences. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted
open scoped ComplexOrder

/-- Proposition 6.1 with equality of complex traces. -/
theorem proposition_6_1 (h : C)
    {I : Type} [Fintype I] [Nonempty I] {A : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hn : τ 1 = 1) (ht : ∀ a b, τ (a*b)=τ (b*a))
    (T : I → A) (hp : ∀ i, 0 ≤ T i) (hs : ∑ i, T i = 1) :
    MatrixLimitPOVM (fun i j => τ (T i * T j)) :=
  exact_povm_of_pair_comparison (theorem_5_1_v2 h) τ hn ht T hp hs

theorem corollary_6_2 (h : PentagonInfima) (n : ℕ) (hn : 1 ≤ n) : E n :=
  all_E_of_C (cycle_infima_iff.mpr h) n hn

/-- The strict inequality is for the objective in (1.1). -/
theorem corollary_1_5_cycle :
    FiniteInfimumGap (cycleObjective (fun _ : Fin 5 => 1)) :=
  five_cycle_infimum_gap_of_splitting pentagon_splitting

theorem odd_weighted_gap {n : ℕ} [NeZero n] (hn : 5 ≤ n) (ho : Odd n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) : FiniteInfimumGap (cycleObjective w) :=
  strict_infimum_gap (odd_cycle_gap ho hn w hw not_C)

theorem corollary_18_1_ge_four {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (SameInfima (cycleObjective w) ↔ Even n) ∧
    (Odd n → FiniteInfimumGap (cycleObjective w)) := by
  have hg (ho : Odd n) : FiniteInfimumGap (cycleObjective w) := by
    apply odd_weighted_gap _ ho w hw
    obtain ⟨k,hk⟩ := ho
    omega
  refine ⟨⟨fun h => ?_,fun he => (cycle_infimum_iff w).mp
    (even_cycle_transfer he w (fun i => (hw i).le))⟩,hg⟩
  by_contra he
  exact (same_infima_iff _).mp h (hg (Nat.not_even_iff_odd.mp he))
