import SynchronousBinary.Eight.Words.IntervalWordPositions
import SynchronousBinary.Eight.Words.IntervalWordMaximum

/-! Both endpoint estimates for the actual partition, with constants independent
of R: starts have deficit at most 3*2^(-(3+3R)), and internal positions have
deficit at least 1/25. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord

theorem start_fraction_error {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    |periodicFraction ((word m S p R).rotate (start S p R j))-23/28|≤1/(2:ℝ)^(3+3*R) := by
  obtain ⟨t,ht⟩ := rotation_at_start S p R j
  simp only [ht,interval,List.append_assoc]
  exact markerPrefix_fraction_error R _

theorem start_normalized_deficit {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (j : Fin m) :
    1-periodicFraction ((word m S p R).rotate (start S p R j))/periodicFraction (word m S p R)≤
      3/(2:ℝ)^(3+3*R) := by
  have hm : 0<m := j.pos
  have hM := (word_maximum_bounds m hm S p R).1
  have hMpos : 0<periodicFraction (word m S p R) := by linarith
  have hmax := (abs_le.mp (word_maximum_error m hm S p R)).2
  have hstart := (abs_le.mp (start_fraction_error S p R j)).1
  have he0 : 0≤1/(2:ℝ)^(3+3*R) := by positivity
  have he : 1-periodicFraction ((word m S p R).rotate (start S p R j))/
      periodicFraction (word m S p R)=
      (periodicFraction (word m S p R)-periodicFraction ((word m S p R).rotate (start S p R j)))/
        periodicFraction (word m S p R) := by field_simp
  rw [he,div_le_iff₀ hMpos]
  have he3 : (3:ℝ)/(2:ℝ)^(3+3*R)=3*(1/(2:ℝ)^(3+3*R)) := by ring
  rw [he3]
  nlinarith [mul_nonneg he0 (show 0≤3*periodicFraction (word m S p R)-2 by linarith)]

theorem word_endpoints (m : ℕ) (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    (∀ j : Fin m, start S p R j<(word m S p R).length ∧
      1-periodicFraction ((word m S p R).rotate (start S p R j))/periodicFraction (word m S p R)≤
        3/(2:ℝ)^(3+3*R)) ∧
    (∀ i : Fin (word m S p R).length, (∀ j : Fin m, i.val≠start S p R j) →
      1/25≤1-periodicFraction ((word m S p R).rotate i.val)/periodicFraction (word m S p R)) := by
  refine ⟨fun j => ⟨start_lt S p R j,start_normalized_deficit S p R j⟩,?_⟩
  intro i hi
  exact nonmarker_normalized_gap m hm S p R i.val (rotation_off_starts S p R hS i.val i.isLt hi)

end SynchronousBinary.IntervalWord
