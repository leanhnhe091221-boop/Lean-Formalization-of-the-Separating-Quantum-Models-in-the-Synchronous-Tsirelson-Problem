import SynchronousBinary.Tsirelson.Unbalanced
import SynchronousBinary.Tsirelson.UnbalancedLimitExtreme
import SynchronousBinary.Tsirelson.UnbalancedKernelGeneric
import SynchronousBinary.Tsirelson.UnbalancedStationary

/-! Proposition 3.3 and the necessary part of Theorem 1.3(i). -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open MatrixAnalysis FourSubspaces

/-- Proposition 3.3. The same open dense set of coefficients works through
the prescribed size bound, for both stability and the quadratic identity. -/
theorem generic_stationary_stability (D : ℕ) :
    ∃ Ω : Set (Fin 6 → ℝ), IsOpen Ω ∧ Dense Ω ∧
      ∀ k : ℕ, 0 < k → k ≤ D → ∀ a ∈ Ω, ∀ P : Fin 4 → CMatrix k,
      (∀ i, IsMatrixProjection (P i)) → IrreducibleFour P → StationaryFour a P →
      (∑ i, (P i).rank) < 2 * k →
      Stable (fun i => LinearMap.range (P i).mulVecLin) ∧
        ∑ i, (((P i).rank : ℝ) - (k : ℝ)/2)^2 = 1 := by
  obtain ⟨Ω, ho, hd, hk⟩ := generic_kernel D
  exact ⟨Ω, ho, hd, fun _ _ hD a ha => stationary_stable_of_kernelCondition (hk a ha) hD⟩

theorem generic_four_rank : GenericFourRank := by
  intro D _
  obtain ⟨Ω, _, hd, h⟩ := generic_stationary_stability D
  exact ⟨Ω, hd, fun k hk hD a ha P hp hir hst hs => (h k hk hD a ha P hp hir hst hs).2⟩

/-- Realization in the exact size singled out by (3.9). -/
theorem unbalanced_extreme_realization {M : Moments (Fin 4)}
    (hm : M ∈ (D 4).extremePoints ℝ) (hne : ∃ i, M i i ≠ 1 / 2) :
    ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
      ∑ i, (M i i - 1 / 2)^2 = 1 / (d : ℝ)^2 :=
  unbalanced_extreme_of_generic_rank generic_four_rank M hm hne

/-- Theorem 1.3(i), least size, divisibility and necessary marginal patterns. -/
theorem unbalanced_extreme_classification {M : Moments (Fin 4)}
    (hm : M ∈ (D 4).extremePoints ℝ) (hne : ∃ i, M i i ≠ 1 / 2) :
    ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
      (d : ℝ) = (Real.sqrt (∑ i, (M i i - 1 / 2)^2))⁻¹ ∧
      MarginalPattern (fun i => M i i) d ∧
      ∀ D : ℕ, 0 < D → M ∈ fixedSizeMoments (Fin 4) D → d ∣ D ∧ d ≤ D :=
  unbalanced_least_size hne (subset_closure (unbalanced_extreme_realization hm hne))

end SynchronousBinary.Tsirelson
