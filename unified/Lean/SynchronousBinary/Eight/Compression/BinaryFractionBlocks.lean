import SynchronousBinary.Eight.Compression.BinaryFractionRepetition
import Mathlib.Data.List.Rotate

/-! Reading inside a repeated block agrees with its periodic phase up to an
error exponentially small in the number of digits left in the block. -/
namespace SynchronousBinary.BinaryWord

lemma repeat_append_succ (a b : List Bool) (n : ℕ) :
    (List.replicate (n+1) (a++b)).flatten=a++(List.replicate n (b++a)).flatten++b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih]
    simp [List.replicate_succ,List.append_assoc]

lemma rotate_repeated_one (w : List Bool) (n : ℕ) :
    ((List.replicate n w).flatten).rotate 1=(List.replicate n (w.rotate 1)).flatten := by
  cases n with
  | zero => simp
  | succ n =>
    cases w with
    | nil => simp
    | cons a w =>
      rw [List.rotate_cons_succ,List.rotate_zero,repeat_append_succ]
      simp [List.replicate_succ,List.rotate_cons_succ,List.append_assoc]

theorem rotate_repeated (w : List Bool) (n i : ℕ) :
    ((List.replicate n w).flatten).rotate i=(List.replicate n (w.rotate i)).flatten := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← List.rotate_rotate _ i 1,ih,rotate_repeated_one,List.rotate_rotate]

theorem periodicFraction_repeated_rotate (w : List Bool) (hw : 0<w.length) (n : ℕ) (hn : 0<n)
    (i : ℕ) : periodicFraction ((List.replicate n w).flatten.rotate i)=periodicFraction (w.rotate i) := by
  rw [rotate_repeated]
  exact periodicFraction_repeat _ (by simpa using hw) n hn

lemma rotate_append_offset (a b c : List Bool) (i : ℕ) (hi : i≤b.length) :
    (a++(b++c)).rotate (a.length+i)=b.drop i++(c++a++b.take i) := by
  rw [← List.rotate_rotate _ a.length i,List.rotate_append_length_eq,List.append_assoc]
  rw [List.rotate_eq_drop_append_take (by simp; omega),List.drop_append_of_le_length hi,
    List.take_append_of_le_length hi]
  simp only [List.append_assoc]

theorem periodic_block_error (a b w : List Bool) (n i d : ℕ)
    (hi : i<(List.replicate n w).flatten.length)
    (hd : d≤(List.replicate n w).flatten.length-i) :
    |periodicFraction ((a++((List.replicate n w).flatten++b)).rotate (a.length+i))-
      periodicFraction (w.rotate i)|≤1/(2:ℝ)^d := by
  let c := (List.replicate n w).flatten
  change i<c.length at hi
  change d≤c.length-i at hd
  have hc : 0<c.length := by omega
  have hn : 0<n := by
    rw [repeat_length] at hc
    by_contra hn
    have hn0 : n=0 := by omega
    simp [hn0] at hc
  have hw : 0<w.length := by
    rw [repeat_length] at hc
    by_contra hw
    have hw0 : w.length=0 := by omega
    simp [hw0] at hc
  have hp : 0<(c.drop i).length := by simp only [List.length_drop]; omega
  have he := periodicFraction_common_prefix (c.drop i) (b++a++c.take i) (c.take i)
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  rw [← List.rotate_eq_drop_append_take hi.le] at he
  change |periodicFraction (c.drop i++(b++a++c.take i))-
    periodicFraction ((List.replicate n w).flatten.rotate i)|≤1/(2:ℝ)^(c.drop i).length at he
  rw [periodicFraction_repeated_rotate w hw n hn] at he
  rw [rotate_append_offset a c b i hi.le]
  apply he.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul,List.length_drop]
  exact pow_le_pow_right₀ (by norm_num) hd

end SynchronousBinary.BinaryWord
