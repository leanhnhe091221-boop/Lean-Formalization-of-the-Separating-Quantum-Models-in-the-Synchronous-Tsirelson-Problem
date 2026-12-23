import SynchronousBinary.Eight.Words.IntervalWordCoordinateDefinitions
import SynchronousBinary.Eight.Words.IntervalWordLength
import SynchronousBinary.Eight.Words.IntervalWordCommonSupport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Take

/-! The local interval coordinates enumerate every actual global position
exactly once; the equivalence is the prefix length plus the local index. -/
noncomputable section
namespace SynchronousBinary.IntervalWord
open scoped BigOperators

theorem start_eq_sum {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    start S p R j=∑ i : Fin j.val,
      (interval S (p (Fin.castLE j.isLt.le i)) R ((Fin.castLE j.isLt.le i).val == 0)).length := by
  rw [start,← Fin.ofFn_take_eq_take_ofFn j.isLt.le]
  simp only [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

def positionEquiv {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    Position S p R ≃ Fin (word m S p R).length :=
  finSigmaFinEquiv.trans (finCongr (word_length m S p R).symm)

theorem positionEquiv_index {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (i : Position S p R) : (positionEquiv S p R i).val=start S p R i.1+i.2.val := by
  simp only [positionEquiv,Equiv.trans_apply,finCongr_apply,Fin.val_cast,finSigmaFinEquiv_apply,start_eq_sum]

theorem positionLabel_surjective {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    Function.Surjective (positionLabel S p R) := fun j =>
  ⟨⟨j,⟨0,interval_length_pos S (p j) R (j.val == 0)⟩⟩,rfl⟩

theorem positionLevel_bounds {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (i : Position S p R) :
    0≤positionLevel S p R i ∧ positionLevel S p R i≤1 :=
  normalizedRead_bounds (lt_of_le_of_lt (Nat.zero_le i.1.val) i.1.isLt) S p hS R _

theorem position_fiber_sum {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j : Fin m) (f : Position S p R → ℝ) :
    (∑ i with positionLabel S p R i=j, f i)=
      ∑ i : Fin (interval S (p j) R (j.val == 0)).length, f ⟨j,i⟩ := by
  rw [Finset.sum_filter,Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro i _
    exact if_pos rfl
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg hb
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end SynchronousBinary.IntervalWord
