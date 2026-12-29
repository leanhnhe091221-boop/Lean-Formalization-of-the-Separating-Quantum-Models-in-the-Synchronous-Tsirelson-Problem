import SynchronousBinary.Tsirelson.Four
import SynchronousBinary.Tsirelson.UnbalancedMarginals

/-! The complete extreme-point statement of §1.3. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

theorem theorem_1_3 :
    (∀ M ∈ (D 4).extremePoints ℝ, MatrixRealizable M) ∧
    (∀ M ∈ (D 4).extremePoints ℝ, (∃ i, M i i ≠ 1/2) →
      ∃ d : ℕ, 0 < d ∧ M ∈ fixedSizeMoments (Fin 4) d ∧
        (d : ℝ) = (Real.sqrt (∑ i, (M i i - 1/2)^2))⁻¹ ∧
        MarginalPattern (fun i => M i i) d ∧
        ∀ e : ℕ, 0 < e → M ∈ fixedSizeMoments (Fin 4) e → d ∣ e ∧ d ≤ e) ∧
    (∀ t : Fin 4 → ℝ, (∃ i, t i ≠ 1/2) →
      (t ∈ extremeMarginals ↔ ∃ d : ℕ, 0 < d ∧ MarginalPattern t d)) ∧
    (∀ m : Moments (Fin 4), (∀ i, m i i = 1/2) →
      (m ∈ (D 4).extremePoints ℝ ↔
        ∃ x y : Fin 4 → ℝ, (∀ i, x i ^ 2 + y i ^ 2 = 1) ∧
          (∀ i j, 4 * m i j - 1 = x i * x j + y i * y j) ∧ ThreeLines x y)) ∧
    (∀ m : Moments (Fin 4), (∀ i, m i i = 1/2) → m ∈ (D 4).extremePoints ℝ →
      IsLeast {d : ℕ | 0 < d ∧ m ∈ fixedSizeMoments (Fin 4) d} 2) :=
  ⟨fun _ => extreme_has_matrix, fun _ => unbalanced_extreme_classification,
    unbalanced_extreme_marginals, fun _ => balanced_extreme_iff,
    fun _ => balanced_extreme_least_size⟩

end SynchronousBinary.Tsirelson
