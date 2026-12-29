import SynchronousBinary.Tsirelson.HornExchange
import SynchronousBinary.Tsirelson.HornRankFlags
import SynchronousBinary.Tsirelson.HornLimit
import SynchronousBinary.Tsirelson.PentagonConsequences

/-! The triangle in Corollary 18.1. We prove the needed two-variable
spectral approximation directly by two exchanges on a uniform grid. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Weighted
open scoped ComplexOrder

namespace Weighted.Horn

theorem exchange : Exchange (fun A => MatrixPolar A) := by
  apply exchange_of_rank
  intro D B _ _ _ hp τ h1 ht E he ho η h
  exact precise_flags hp τ h1 ht E he ho h

theorem grid_approx : GridApprox := grid_of_exchange exchange

theorem horn_pair : HornPair := horn_pair_of_grid grid_approx

theorem triangle_infima (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    SameInfima (cycleObjective w) :=
  (cycle_infimum_classification horn_pair not_C le_rfl w hw).1.mpr (.inl rfl)

end Weighted.Horn

theorem corollary_18_1 {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    (SameInfima (cycleObjective w) ↔ n = 3 ∨ Even n) ∧
    (n ≠ 3 → Odd n → FiniteInfimumGap (cycleObjective w)) :=
  cycle_infimum_classification Horn.horn_pair not_C hn w hw

end SynchronousBinary.Tsirelson
