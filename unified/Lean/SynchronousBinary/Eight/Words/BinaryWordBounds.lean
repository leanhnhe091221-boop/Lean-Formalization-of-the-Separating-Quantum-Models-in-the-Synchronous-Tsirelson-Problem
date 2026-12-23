import SynchronousBinary.Eight.Words.BinaryWordNumeral

/-! Mixed binary words have numerators strictly between zero and the periodic
fraction denominator. -/
namespace SynchronousBinary.BinaryWord

theorem numeral_pos (w : List Bool) (h : true ∈ w) : 0<numeral w := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rw [numeral_cons]
    rcases List.mem_cons.mp h with ha|hw
    · subst a
      simp only [Bool.toNat_true,one_mul]
      positivity
    · exact lt_of_lt_of_le (ih hw) (Nat.le_add_right _ _)

theorem numeral_complement (w : List Bool) :
    numeral w+numeral (w.map Bool.not)+1=2^w.length := by
  induction w with
  | nil => simp [numeral]
  | cons a w ih =>
    simp only [List.map_cons,numeral_cons,List.length_cons,List.length_map,pow_succ]
    cases a <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true,zero_mul,one_mul,add_zero,zero_add] <;> omega

theorem numeral_lt_period_denominator (w : List Bool) (h : false ∈ w) :
    numeral w<2^w.length-1 := by
  have hp := numeral_pos (w.map Bool.not) (List.mem_map.mpr ⟨false,h,rfl⟩)
  have hc := numeral_complement w
  omega

end SynchronousBinary.BinaryWord
