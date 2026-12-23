import SynchronousBinary.Eight.Compression.BinaryFractionBounds

/-! Repeating a finite period changes its finite encoding but preserves the
periodic binary fraction. This permits comparison at any fixed prefix depth. -/
namespace SynchronousBinary.BinaryWord

lemma repeat_length (w : List Bool) (n : ℕ) :
    (List.replicate n w).flatten.length=n*w.length := by
  simp

lemma repeat_numeral_identity (w : List Bool) (n : ℕ) :
    (numeral (List.replicate n w).flatten:ℝ)*((2:ℝ)^w.length-1)=
      (numeral w:ℝ)*((2:ℝ)^(n*w.length)-1) := by
  induction n with
  | zero => simp [numeral]
  | succ n ih =>
    simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,
      List.append_nil,numeral_append_words,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.succ_mul,pow_add]
    linear_combination (2:ℝ)^w.length*ih

theorem periodicFraction_repeat (w : List Bool) (hw : 0<w.length) (n : ℕ) (hn : 0<n) :
    periodicFraction (List.replicate n w).flatten=periodicFraction w := by
  have h₀ := periodic_denominator_pos w hw
  have h₁ := periodic_denominator_pos (List.replicate n w).flatten (by
    rw [repeat_length]
    exact Nat.mul_pos hn hw)
  unfold periodicFraction
  apply (div_eq_div_iff h₁.ne' h₀.ne').mpr
  simpa only [repeat_length] using repeat_numeral_identity w n

end SynchronousBinary.BinaryWord
