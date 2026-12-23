import SynchronousBinary.Eight.Words.IntervalWordWeightLimit
import SynchronousBinary.Eight.Words.IntervalWordDistributions

/-! Proposition word: one actual primitive cyclic binary word simultaneously
has the geometric interval bounds and encodes the given symmetric matrix in
its normalized double-kernel coefficients. The maximum is over all pairs. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord Filter
open scoped Topology BigOperators

theorem exists_encoding_word (m : ℕ) (hm : 0<m) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (z c₀ α : ℝ),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j l, l∈S → 0≤p j l) ∧
      (∀ j, ∑ l∈S, p j l=1) ∧ 0<z ∧ 0<α ∧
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
      (∀ R j, 1 ≤ intervalNormalization S p R j) ∧
      (∀ j, Tendsto (fun R : ℕ => intervalNormalization S p R j) atTop (𝓝 z)) ∧
      Tendsto (maxWeightError hm S p Q c₀ α) atTop (𝓝 0) := by
  obtain ⟨S,p,z,c₀,α,hne,hS,hp,hsum,hz,hα,hnorm,hweights⟩ := exists_encoding_weights m hm Q hQ
  obtain ⟨hword,hsupport,hmaximum,_⟩ := interval_distributions m hm S p hS hp hsum
  exact ⟨S,p,z,c₀,α,hne,hS,hp,hsum,hz,hα,hword,hsupport,hmaximum,
    fun R j => empirical_normalization_lower S p (fun l hl => le_trans (by norm_num) (hS l hl)) R j,
    hnorm,hweights⟩

end SynchronousBinary.IntervalWord
