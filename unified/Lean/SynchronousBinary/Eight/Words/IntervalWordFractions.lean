import SynchronousBinary.Eight.Words.IntervalWordLength
import SynchronousBinary.Eight.Compression.BinaryFractionBounds

/-! Exact marker values and periodic-fraction bounds at the prescribed starts.
No hypothesis on the tail is needed. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord

lemma markerPrefix_succ (R : ℕ) :
    markerPrefix (R+1)=markerPrefix R++[true,false,false] := by
  simp [markerPrefix,List.replicate_succ',List.flatten_append]

lemma markerPrefix_value (R : ℕ) :
    prefixValue (markerPrefix R)=23/28-(4/7)/(2:ℝ)^(3+3*R) := by
  induction R with
  | zero => norm_num [markerPrefix,prefixValue,numeral,Nat.ofDigits]
  | succ R ih =>
    rw [markerPrefix_succ,prefixValue_append,ih,prefix_length]
    have hv : prefixValue [true,false,false]=(1:ℝ)/2 := by
      norm_num [prefixValue,numeral,Nat.ofDigits]
    rw [hv,show 3+3*(R+1)=(3+3*R)+3 by omega,pow_add]
    field_simp
    ring

theorem markerPrefix_fraction_error (R : ℕ) (t : List Bool) :
    |periodicFraction (markerPrefix R++t)-23/28|≤1/(2:ℝ)^(3+3*R) := by
  have hp : 0<(markerPrefix R++t).length := by
    rw [List.length_append,prefix_length]
    omega
  obtain ⟨hlo,hhi⟩ := periodicFraction_prefix_bounds (markerPrefix R) t hp
  rw [markerPrefix_value] at hlo hhi
  rw [prefix_length] at hhi
  have hnonneg : 0≤1/(2:ℝ)^(3+3*R) := by positivity
  have he : (4/7:ℝ)/(2:ℝ)^(3+3*R)=(4/7)*(1/(2:ℝ)^(3+3*R)) := by ring
  rw [he] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

theorem nonmarker_fraction_bound (a b : Bool) (t : List Bool)
    (h : a≠true ∨ b≠true) : periodicFraction (a::b::t)≤3/4 := by
  have hb := (periodicFraction_prefix_bounds [a,b] t (by simp)).2
  change periodicFraction (a::b::t)≤prefixValue [a,b]+1/(2:ℝ)^2 at hb
  have hv : prefixValue [a,b]+1/(2:ℝ)^2≤3/4 := by
    cases a <;> cases b <;> norm_num [prefixValue,numeral,Nat.ofDigits] at *
  exact hb.trans hv

end SynchronousBinary.IntervalWord
