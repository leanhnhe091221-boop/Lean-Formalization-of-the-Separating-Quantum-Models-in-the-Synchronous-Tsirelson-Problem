import SynchronousBinary.Eight.Words.IntervalWordCycleDefinitions
import SynchronousBinary.Eight.Words.IntervalWordOperatorWeights
import SynchronousBinary.Eight.Words.IntervalWordCommonSupport
import SynchronousBinary.Eight.Words.IntervalWordCycleEstimates

/-! The actual cyclic indices carry exactly the interval masses and weights,
with the same uniform support and endpoint estimates. -/
namespace SynchronousBinary.IntervalWord
open scoped BigOperators

lemma cycleLevel_equiv {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (i : Position S p R) :
    cycleLevel S p R (cycleEquiv hm S p R i)=positionLevel S p R i := by
  simp only [cycleLevel,cycleEquiv_index,positionLevel]

lemma cycle_length {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    (word m S p R).length-1+1=(word m S p R).length :=
  Nat.sub_add_cancel (show 1≤(word m S p R).length from
    lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩))

theorem cycle_geometry {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    (∀ i, 1/(2:ℝ)^(7+S.sup id)≤cycleLevel S p R i ∧ cycleLevel S p R i≤1) ∧
    (∀ j, 1-cycleLevel S p R ((cyclePartition hm S p R).first j)≤3/(2:ℝ)^(3+3*R)) ∧
    (∀ i, i≠(cyclePartition hm S p R).first ((cyclePartition hm S p R).label i) →
      1/25≤1-cycleLevel S p R i) := by
  refine ⟨fun i => ⟨normalizedRead_lower hm S p hS R _,
    (normalizedRead_bounds hm S p hS R _).2⟩,?_,cycle_interior_deficit hm S p hS R⟩
  intro j
  simp only [cycleLevel,cyclePartition_first]
  exact start_normalized_deficit S p R j

theorem cycle_mass {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j : Fin m) :
    ClockPartition.mass (cyclePartition hm S p R).label (cycleLevel S p R) j=
      ClockPartition.mass (positionLabel S p R) (positionLevel S p R) j := by
  simp only [ClockPartition.mass,Finset.sum_filter]
  rw [←(cycleEquiv hm S p R).sum_comp]
  simp only [cyclePartition_label,cycleLevel_equiv]

lemma cycle_double_sum {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j l : Fin m) (F : ℝ → ℝ → ℝ) :
    (∑ i with (cyclePartition hm S p R).label i=j,
      ∑ k with (cyclePartition hm S p R).label k=l, F (cycleLevel S p R i) (cycleLevel S p R k))=
    (∑ i with positionLabel S p R i=j,
      ∑ k with positionLabel S p R k=l, F (positionLevel S p R i) (positionLevel S p R k)) := by
  simp only [Finset.sum_filter]
  rw [←(cycleEquiv hm S p R).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [←(cycleEquiv hm S p R).sum_comp]
  simp only [cyclePartition_label,cycleLevel_equiv]

theorem cycle_weight {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j l : Fin m) :
    ClockPartition.weight (cyclePartition hm S p R).label (cycleLevel S p R) 256 j l=
      intervalWeight S p R j l := by
  rw [←position_weight S p R j l]
  simp only [ClockPartition.weight,cycle_mass,cycle_double_sum]

end SynchronousBinary.IntervalWord
