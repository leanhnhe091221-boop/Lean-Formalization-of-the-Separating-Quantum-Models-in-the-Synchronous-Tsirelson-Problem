import SynchronousBinary.Eight.Words.IntervalWordWeakConvergence
import SynchronousBinary.Eight.Words.IntervalWordEndpoints

/-! The full prescribed-interval-distribution lemma, for the explicit words
used in the paper. Every conclusion holds for the same construction. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord Filter
open scoped Topology BigOperators

theorem interval_distributions (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 3≤l) (hp : ∀ j l, l∈S → 0≤p j l)
    (hsum : ∀ j, ∑ l∈S, p j l=1) :
    (∀ R, true∈word m S p R ∧ false∈word m S p R ∧
      Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get ∧
      |((word m S p R).length:ℝ)-(m:ℝ)*(R:ℝ)^2|≤
        (m:ℝ)*(3*(R:ℝ)+7+∑ l∈S, (l:ℝ)) ∧
      (∀ i : Fin (word m S p R).length,
        periodicFraction ((word m S p R).rotate i.val)≤periodicFraction (word m S p R)) ∧
      (∀ j : Fin m, start S p R j<(word m S p R).length ∧
        1-normalizedRead S p R (start S p R j)≤3/(2:ℝ)^(3+3*R)) ∧
      (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
        1/25≤1-normalizedRead S p R i.val)) ∧
    (0<1/(2:ℝ)^(7+S.sup id) ∧ ∀ (R : ℕ) (i : Fin (word m S p R).length),
      1/(2:ℝ)^(7+S.sup id)≤normalizedRead S p R i.val ∧ normalizedRead S p R i.val≤1) ∧
    Tendsto (fun R : ℕ => periodicFraction (word m S p R)) atTop (𝓝 (23/28)) ∧
    (∀ (j : Fin m) (f : ℝ → ℝ), ContinuousOn f (Set.Icc 0 1) →
      Tendsto (fun R : ℕ => empirical S p R j f) atTop
        (𝓝 (∑ l∈S, p j l*PeriodicKernel.sigma l f))) := by
  have hS2 : ∀ l∈S, 2≤l := fun l hl => le_trans (by norm_num) (hS l hl)
  have hS0 : ∀ l∈S, 0<l := fun l hl => lt_of_lt_of_le (by norm_num) (hS l hl)
  refine ⟨?_,word_uniform_positive_support m hm S p hS2,word_maximum_limit m hm S p,
    fun j f hf => empirical_tendsto S p hS hp hsum j f hf⟩
  intro R
  obtain ⟨htrue,hfalse⟩ := word_mixed m hm S p R
  obtain ⟨hstart,hoff⟩ := word_endpoints m hm S p hS2 R
  exact ⟨htrue,hfalse,word_primitive m hm S p R hS2,word_length_error m S p R hS0 hp hsum,
    fun i => word_rotation_le m hm S p R hS2 i.val i.isLt,hstart,hoff⟩

end SynchronousBinary.IntervalWord
