import SynchronousBinary.Tsirelson.WeightedEliminate
import SynchronousBinary.Tsirelson.Cycle

/-! Section 18.1, odd cycles of length at least five. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted
open scoped ComplexOrder

theorem odd_to_five_cycle {n : ℕ} [NeZero n] (hn : Odd n) (h5 : 5 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (h : CycleTransfer w) : C := by
  intro H _ _ _ N τ h₁ ht hf hno hfin
  let σ : State N.toStarSubalgebra :=
    { val := τ.toLinearMap
      one := h₁
      cyclic := ht
      positive := by
        intro x
        apply (Complex.nonneg_iff.mp (τ.map_nonneg _)).1
        change 0 ≤ star (x : H →L[ℂ] H) * (x : H →L[ℂ] H)
        exact star_mul_self_nonneg _ }
  exact odd_to_five σ hn h5 w hw (h N τ h₁ ht hf hno hfin)

theorem odd_obstruction {n : ℕ} [NeZero n] (hn : Odd n) (h5 : 5 ≤ n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (h : ¬C) : ¬CycleTransfer w :=
  fun ht => h (odd_to_five_cycle hn h5 w hw ht)

end SynchronousBinary.Tsirelson.Weighted
