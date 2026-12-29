import SynchronousBinary.Tsirelson.PermuteRatio

/-! Simultaneous rescaling of the five field coefficients and labeled
roots, fixing all weights and the square roots at the edges. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute

def BaseScale {n : ℕ} (r : Rigid.Site n → ℝ) (x : Fin 8 → ℝ) (q : Rigid.Weights n) : Prop :=
  ∀ t : ℚ, t ≠ 0 → ∃ L : Subfield ℝ, ∃ s : Rigid.Site n → L,
    (∀ i, (s i : ℝ) = r i) ∧ ∃ σ : L ≃ₐ[ℚ] L, (∀ i, σ (s i) = (t : L) * s i) ∧
      (∀ i, ∃ y : L, (y : ℝ) = x i ∧ σ y = if i.val < 3 then y else (t : L) * y) ∧
      (∀ i, ∃ y : L, (y : ℝ) = q.first.g i ∧ σ y = y) ∧
      ∀ i, ∃ y : L, (y : ℝ) = q.second.g i ∧ σ y = y

end SynchronousBinary.Tsirelson.Permute
