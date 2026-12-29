import Mathlib.NumberTheory.Real.Irrational

/-! The alternative for each pair of coefficients in Proposition 9.2(iii).
The exponents and constants are uniform over the specialization parameter. -/

set_option autoImplicit false

noncomputable section
namespace SynchronousBinary.Tsirelson.Word

def GoodRatio (k n : ℕ) (C α β : ℝ) : Prop :=
  Irrational (α / β) ∨ ∃ (A B : ℕ) (δ : ℝ),
    0 < A ∧ 0 < B ∧ Nat.Coprime A B ∧ A * B ≤ n ^ k ∧ 0 < δ ∧
    δ ≤ C / n ∧ α = A * δ ∧ β = B * δ

theorem GoodRatio.mono {k k' n : ℕ} {C C' α β : ℝ}
    (h : GoodRatio k n C α β) (hn : 0 < n) (hk : k ≤ k') (hc : C ≤ C') :
    GoodRatio k' n C' α β := by
  rcases h with hi | ⟨A, B, δ, hA, hB, hc', hh, hp, hd, he⟩
  · exact .inl hi
  exact .inr ⟨A, B, δ, hA, hB, hc',
    hh.trans (Nat.pow_le_pow_right hn hk), hp,
    hd.trans (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)), he⟩

end SynchronousBinary.Tsirelson.Word
