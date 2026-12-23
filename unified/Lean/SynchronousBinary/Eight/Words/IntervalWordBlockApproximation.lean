import SynchronousBinary.Eight.Compression.BinaryFractionBlocks
import SynchronousBinary.Eight.Words.IntervalWordMaximum

/-! The bulk periodic-block comparison after normalization by the actual
maximum. The estimate is uniform in the position and the block. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord

lemma normalized_fraction_difference (M x y : ℝ) (hM : 25/32≤M) (hy : 0≤y ∧ y≤1) :
    |x/M-y/(23/28)|≤2*(|x-y|+|M-23/28|) := by
  have hMpos : 0<M := by linarith
  have hden : 0<M*(23/28) := by positivity
  have hfirst : |(x-y)/M|≤2*|x-y| := by
    rw [abs_div,abs_of_pos hMpos,div_le_iff₀ hMpos]
    nlinarith [abs_nonneg (x-y)]
  have he : 1/M-1/(23/28:ℝ)=((23/28)-M)/(M*(23/28)) := by field_simp
  have hrec : |1/M-1/(23/28:ℝ)|≤2*|M-23/28| := by
    rw [he,abs_div,abs_of_pos hden,abs_sub_comm,div_le_iff₀ hden]
    nlinarith [abs_nonneg (M-23/28)]
  have hsecond : |y*(1/M-1/(23/28:ℝ))|≤2*|M-23/28| := by
    rw [abs_mul,abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy.2).trans hrec
  have hsplit : x/M-y/(23/28)=(x-y)/M+y*(1/M-1/(23/28)) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

theorem normalized_periodic_block_error (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (a b w : List Bool) (n i d : ℕ)
    (hword : word m S p R=a++((List.replicate n w).flatten++b))
    (hi : i<(List.replicate n w).flatten.length)
    (hd : d≤(List.replicate n w).flatten.length-i) :
    |periodicFraction ((word m S p R).rotate (a.length+i))/periodicFraction (word m S p R)-
      periodicFraction (w.rotate i)/(23/28)|≤2*(1/(2:ℝ)^d+1/(2:ℝ)^(3+3*R)) := by
  have hb := periodic_block_error a b w n i d hi hd
  rw [← hword] at hb
  have hM := word_maximum_error m hm S p R
  have h := normalized_fraction_difference (periodicFraction (word m S p R))
    (periodicFraction ((word m S p R).rotate (a.length+i))) (periodicFraction (w.rotate i))
    (word_maximum_bounds m hm S p R).1 (periodicFraction_bounds _)
  exact h.trans (by linarith)

end SynchronousBinary.IntervalWord
