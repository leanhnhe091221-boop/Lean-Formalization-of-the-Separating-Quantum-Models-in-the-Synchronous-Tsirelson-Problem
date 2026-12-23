import SynchronousBinary.Eight.Words.IntervalWordDistributionDefinitions
import SynchronousBinary.Eight.Words.IntervalWordPositiveSupport
import SynchronousBinary.Eight.Words.IntervalWordPositions
import SynchronousBinary.Eight.Words.PeriodicWordAverages

/-! Support bounds for all natural cyclic indices and the geometric tail sum
used to sum the pointwise periodic-block approximation. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord
open scoped BigOperators

theorem normalizedRead_bounds {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R i : ℕ) :
    0≤normalizedRead S p R i ∧ normalizedRead S p R i≤1 := by
  have hk : 0<(word m S p R).length :=
    lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩)
  obtain ⟨hc,hall⟩ := word_uniform_positive_support m hm S p hS
  have hh := hall R ⟨i%(word m S p R).length,Nat.mod_lt _ hk⟩
  simp only [List.rotate_mod] at hh
  exact ⟨(le_of_lt hc).trans hh.1,hh.2⟩

theorem periodic_phase_bounds (l : ℕ) (hl : 3≤l) (i : ℕ) :
    0≤periodicFraction ((period l).rotate i)/(23/28) ∧
      periodicFraction ((period l).rotate i)/(23/28)≤1 := by
  let : NeZero l := ⟨by omega⟩
  let j : Fin l := ⟨i%l,Nat.mod_lt _ (by omega)⟩
  have he := periodic_word_atom l (by omega) (-j)
  simp only [neg_neg] at he
  have hr : (period l).rotate i=(period l).rotate j.val := by
    rw [← List.rotate_mod (period l) i,period_length l (by omega)]
  rw [hr,he]
  obtain ⟨hlo,hhi⟩ := PeriodicKernel.atom_bounds l ((-j).val+1) hl (by omega)
  exact ⟨hlo.le,hhi⟩

lemma sum_inverse_pow_tail (N : ℕ) :
    (∑ i∈Finset.range N, 1/(2:ℝ)^(N-i))≤1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have he : (∑ i∈Finset.range N, 1/(2:ℝ)^(N+1-i))=
        (1/2)*(∑ i∈Finset.range N, 1/(2:ℝ)^(N-i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show N+1-i=(N-i)+1 by omega,pow_succ]
      ring
    rw [he]
    simp only [Nat.add_sub_cancel_left,pow_one]
    linarith

end SynchronousBinary.IntervalWord
