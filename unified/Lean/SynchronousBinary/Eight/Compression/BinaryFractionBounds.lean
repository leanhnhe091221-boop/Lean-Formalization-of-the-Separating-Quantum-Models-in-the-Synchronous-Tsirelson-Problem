import SynchronousBinary.Eight.Compression.BinaryFractionDefinitions
import SynchronousBinary.Eight.Words.BinaryWordBounds

/-! Shared finite prefixes control periodic fractions independently of the
remaining digits. These estimates also apply when the two periods differ. -/
namespace SynchronousBinary.BinaryWord

lemma numeral_append_words (v w : List Bool) :
    numeral (v++w)=numeral v*2^w.length+numeral w := by
  simp [numeral,List.reverse_append,List.map_append,Nat.ofDigits_append,add_comm,mul_comm]

lemma numeral_real_bound (w : List Bool) : (numeral w:ℝ)+1≤(2:ℝ)^w.length := by
  exact_mod_cast (numeral_lt w)

lemma periodic_denominator_pos (w : List Bool) (hw : 0<w.length) :
    0<(2:ℝ)^w.length-1 := by
  have h := one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : w.length≠0)
  linarith

theorem periodicFraction_bounds (w : List Bool) :
    0≤periodicFraction w ∧ periodicFraction w≤1 := by
  by_cases hw : w.length=0
  · have : w=[] := List.length_eq_zero_iff.mp hw
    subst w
    simp [periodicFraction,numeral]
  · have hd := periodic_denominator_pos w (by omega)
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hd.le
    · rw [periodicFraction,div_le_one hd]
      linarith [numeral_real_bound w]

theorem periodicFraction_prefix_bounds (p t : List Bool) (hpt : 0<(p++t).length) :
    prefixValue p≤periodicFraction (p++t) ∧
    periodicFraction (p++t)≤prefixValue p+1/(2:ℝ)^p.length := by
  have hd := periodic_denominator_pos (p++t) hpt
  have hp : (0:ℝ)<2^p.length := by positivity
  have ht : (0:ℝ)<2^t.length := by positivity
  have hpn : (0:ℝ)≤numeral p := Nat.cast_nonneg _
  have htn : (0:ℝ)≤numeral t := Nat.cast_nonneg _
  have hpb := numeral_real_bound p
  have htb := numeral_real_bound t
  simp only [List.length_append,pow_add] at hd
  simp only [prefixValue,periodicFraction,List.length_append,pow_add,numeral_append_words,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · rw [div_le_div_iff₀ hp hd]
    nlinarith
  · rw [← add_div,div_le_div_iff₀ hd hp]
    nlinarith [mul_nonneg hp.le (show 0≤(2:ℝ)^t.length-(numeral t:ℝ)-1 by linarith)]

theorem periodicFraction_common_prefix (p v w : List Bool)
    (hv : 0<(p++v).length) (hw : 0<(p++w).length) :
    |periodicFraction (p++v)-periodicFraction (p++w)|≤1/(2:ℝ)^p.length := by
  obtain ⟨hv0,hv1⟩ := periodicFraction_prefix_bounds p v hv
  obtain ⟨hw0,hw1⟩ := periodicFraction_prefix_bounds p w hw
  rw [abs_le]
  constructor <;> linarith

lemma prefixValue_append (p t : List Bool) :
    prefixValue (p++t)=prefixValue p+prefixValue t/(2:ℝ)^p.length := by
  simp only [prefixValue,numeral_append_words,List.length_append,pow_add,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

end SynchronousBinary.BinaryWord
