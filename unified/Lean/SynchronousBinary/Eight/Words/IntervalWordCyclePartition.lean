import SynchronousBinary.Eight.Words.IntervalWordCoordinates
import SynchronousBinary.Eight.Clocks.ClockIntervalDefinitions

/-! The actual word intervals form a consecutive nonempty cycle partition,
with its order and constancy properties proved from the offset equivalence. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

def cycleEquiv {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    Position S p R ≃ Fin ((word m S p R).length-1+1) :=
  (positionEquiv S p R).trans (finCongr (Nat.sub_add_cancel
    (show 1≤(word m S p R).length from lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩))).symm)

theorem cycleEquiv_index {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (i : Position S p R) : (cycleEquiv hm S p R i).val=start S p R i.1+i.2.val := by
  simp only [cycleEquiv,Equiv.trans_apply,finCongr_apply,Fin.val_cast,positionEquiv_index]

def cyclePartition {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) :
    ClockInterval.Partition ((word m S p R).length-1) (Fin m) where
  label i := ((cycleEquiv hm S p R).symm i).1
  first j := cycleEquiv hm S p R ⟨j,⟨0,interval_length_pos S (p j) R (j.val == 0)⟩⟩
  label_first j := by simp
  first_le i := by
    change (cycleEquiv hm S p R _).val ≤ i.val
    rw [cycleEquiv_index]
    have he := cycleEquiv_index hm S p R ((cycleEquiv hm S p R).symm i)
    rw [Equiv.apply_symm_apply] at he
    dsimp only
    omega
  interval_label i r hlo hhi := by
    let j := ((cycleEquiv hm S p R).symm i).1
    have hi := cycleEquiv_index hm S p R ((cycleEquiv hm S p R).symm i)
    rw [Equiv.apply_symm_apply] at hi
    have hlo' : start S p R j≤r.val := by
      change (cycleEquiv hm S p R _).val≤r.val at hlo
      rw [cycleEquiv_index] at hlo
      simpa only [Nat.add_zero] using hlo
    have hhi' : r.val ≤ i.val := hhi
    have hk : r.val-start S p R j<(interval S (p j) R (j.val == 0)).length := by
      have hlt := ((cycleEquiv hm S p R).symm i).2.isLt
      change _ < (interval S (p j) R (j.val == 0)).length at hlt
      change i.val=start S p R j+_ at hi
      omega
    let q : Position S p R := ⟨j,⟨r.val-start S p R j,hk⟩⟩
    have he : cycleEquiv hm S p R q=r := by
      apply Fin.ext
      rw [cycleEquiv_index]
      dsimp [q]
      omega
    rw [← he,Equiv.symm_apply_apply]

theorem cyclePartition_first {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (j : Fin m) : ((cyclePartition hm S p R).first j).val=start S p R j := by
  simp only [cyclePartition,cycleEquiv_index,Nat.add_zero]

theorem cyclePartition_label {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (R : ℕ) (i : Position S p R) :
    (cyclePartition hm S p R).label (cycleEquiv hm S p R i)=positionLabel S p R i := by
  simp only [cyclePartition,Equiv.symm_apply_apply,positionLabel]

end SynchronousBinary.IntervalWord
