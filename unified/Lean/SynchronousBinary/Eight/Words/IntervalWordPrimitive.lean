import SynchronousBinary.Eight.Words.IntervalWordMarkers
import SynchronousBinary.Eight.Words.IntervalWordFractions
import SynchronousBinary.Eight.Words.BinaryWordRotation

/-! The distinguished interval has the unique maximal cyclic reading. Thus
the actual concatenated word is primitive, for every nonempty interval family
and every R, including vanishing body-block lengths. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord

lemma first_start_lower (R : ℕ) (t : List Bool) :
    prefixValue (markerPrefix R)+(1/4)/(2:ℝ)^(markerPrefix R).length≤
      periodicFraction ((markerPrefix R++suffix true)++t) := by
  have hp : 0<((markerPrefix R++suffix true)++t).length := by
    simp [suffix]
  have hh := (periodicFraction_prefix_bounds (markerPrefix R++suffix true) t hp).1
  have hv : prefixValue (suffix true)=(1:ℝ)/4 := by
    norm_num [suffix,prefixValue,numeral,Nat.ofDigits]
  simpa only [prefixValue_append,hv] using hh

lemma nonfirst_start_upper (R : ℕ) (t : List Bool) :
    periodicFraction ((markerPrefix R++suffix false)++t)≤
      prefixValue (markerPrefix R)+(3/16)/(2:ℝ)^(markerPrefix R).length := by
  have hp : 0<((markerPrefix R++suffix false)++t).length := by
    simp [suffix]
  have hh := (periodicFraction_prefix_bounds (markerPrefix R++suffix false) t hp).2
  have hv : prefixValue (suffix false)=(1:ℝ)/8 := by
    norm_num [suffix,prefixValue,numeral,Nat.ofDigits]
  rw [prefixValue_append,hv] at hh
  have hlen : (markerPrefix R++suffix false).length=(markerPrefix R).length+4 := by
    simp [suffix]
  rw [hlen,pow_add] at hh
  convert hh using 1
  field_simp
  ring

lemma nonfirst_start_lt_first (R : ℕ) (a b : List Bool) :
    periodicFraction ((markerPrefix R++suffix false)++a)<
      periodicFraction ((markerPrefix R++suffix true)++b) := by
  have hlo := first_start_lower R b
  have hhi := nonfirst_start_upper R a
  have he : (3/16:ℝ)/(2:ℝ)^(markerPrefix R).length<
      (1/4:ℝ)/(2:ℝ)^(markerPrefix R).length :=
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by norm_num)
  linarith

lemma first_start_lower_bound (R : ℕ) (t : List Bool) :
    25/32≤periodicFraction ((markerPrefix R++suffix true)++t) := by
  have hh := first_start_lower R t
  rw [markerPrefix_value,prefix_length] at hh
  have hB : (8:ℝ)≤2^(3+3*R) := by
    rw [pow_add]
    norm_num
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=3*R)]
  have ht : 1/(2:ℝ)^(3+3*R)≤1/8 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<8)).mpr
    nlinarith
  have he : (23/28:ℝ)-(4/7)/(2:ℝ)^(3+3*R)+(1/4)/(2:ℝ)^(3+3*R)=
      23/28-(9/28)*(1/(2:ℝ)^(3+3*R)) := by ring
  rw [he] at hh
  linarith

lemma first_start_gt_three_quarters (R : ℕ) (t : List Bool) :
    3/4<periodicFraction ((markerPrefix R++suffix true)++t) := by
  exact lt_of_lt_of_le (by norm_num : (3/4:ℝ)<25/32) (first_start_lower_bound R t)

lemma word_first_prefix (m : ℕ) (S : Finset ℕ) (p : Fin (m+1) → ℕ → ℝ) (R : ℕ) :
    ∃ t, word (m+1) S p R=(markerPrefix R++suffix true)++t := by
  refine ⟨body S (p 0) R++
    (List.ofFn (fun j : Fin m => p j.succ)).flatMap (fun q => interval S q R false),?_⟩
  rw [word_succ,interval]
  simp only [List.append_assoc]

theorem word_unique_maximum (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (hS : ∀ l∈S, 2≤l) (i : ℕ) (hi : 0 < i) (hi' : i<(word m S p R).length) :
    periodicFraction ((word m S p R).rotate i)<periodicFraction (word m S p R) := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨t,ht⟩ := word_first_prefix m S p R
    rcases noninitial_rotation_head m S p R hS i hi hi' with hfirst|hother
    · obtain ⟨u,hu⟩ := hfirst
      rw [hu,ht]
      exact nonfirst_start_lt_first R u t
    · have hh := hother.fraction_bound
      have hh' := first_start_gt_three_quarters R t
      rw [← ht] at hh'
      exact hh.trans_lt hh'

theorem word_primitive (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (hS : ∀ l∈S, 2≤l) :
    Primitive (word m S p R).length (finRotate (word m S p R).length) (word m S p R).get := by
  exact primitive_of_unique_maximum _ (word_unique_maximum m hm S p R hS)

end SynchronousBinary.IntervalWord
