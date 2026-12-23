import SynchronousBinary.Eight.Words.IntervalWordChunks
import SynchronousBinary.Eight.Words.IntervalWordMaximum

/-! A single positive compact support interval contains every normalized
cyclic reading, for every R and every interval. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord

theorem word_true_window (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 0<l) (i : ℕ) (hi : i<(word m S p R).length) :
    true∈((word m S p R).rotate i).take (7+S.sup id) := by
  have h := bounded_blocks_rotate (7+S.sup id) (by omega) (wordChunks m S p R)
    (wordChunks_good m S p R hS) i (by simpa only [wordChunks_flatten] using hi)
  simpa only [wordChunks_flatten] using h

theorem word_fraction_lower (m : ℕ) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 0<l) (i : ℕ) (hi : i<(word m S p R).length) :
    1/(2:ℝ)^(7+S.sup id)≤periodicFraction ((word m S p R).rotate i) := by
  exact periodicFraction_lower_of_true_mem_take _ _ (word_true_window m S p R hS i hi)

theorem word_uniform_positive_support (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) :
    0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
      1/(2:ℝ)^(7+S.sup id)≤
        periodicFraction ((word m S p R).rotate i.val)/periodicFraction (word m S p R) ∧
      periodicFraction ((word m S p R).rotate i.val)/periodicFraction (word m S p R)≤1 := by
  refine ⟨by positivity,?_⟩
  intro R i
  obtain ⟨hMlo,hMhi⟩ := word_maximum_bounds m hm S p R
  have hMpos : 0<periodicFraction (word m S p R) := by linarith
  have hu0 := (periodicFraction_bounds ((word m S p R).rotate i.val)).1
  constructor
  · apply le_trans (word_fraction_lower m S p R (fun l hl => by have := hS l hl; omega) i.val i.isLt)
    apply (le_div_iff₀ hMpos).mpr
    nlinarith
  · rw [div_le_one hMpos]
    exact word_rotation_le m hm S p R hS i.val i.isLt

end SynchronousBinary.IntervalWord
