import SynchronousBinary.Eight.Words.IntervalWordCyclePartition
import SynchronousBinary.Eight.Words.IntervalWordEndpoints
import SynchronousBinary.Eight.Clocks.ClockIntervalEstimates

/-! Quantitative interval-subspace estimates for the actual constructed
cyclic word. Both constants are uniform in the Hilbert multiplicity space. -/
universe u
namespace SynchronousBinary.IntervalWord
open ClockCoordinates

theorem cycle_interior_deficit {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) (i : Fin ((word m S p R).length-1+1))
    (hi : i≠(cyclePartition hm S p R).first ((cyclePartition hm S p R).label i)) :
    1/25≤1-normalizedRead S p R i.val := by
  have hlen : (word m S p R).length-1+1=(word m S p R).length :=
    Nat.sub_add_cancel (show 1≤(word m S p R).length from
      lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩))
  have hall : ∀ j : Fin m, i.val≠start S p R j := by
    intro j hj
    have he : i=(cyclePartition hm S p R).first j :=
      Fin.ext (hj.trans (cyclePartition_first hm S p R j).symm)
    have hlabel : (cyclePartition hm S p R).label i=j := by
      rw [he,(cyclePartition hm S p R).label_first]
    apply hi
    rw [hlabel]
    exact he
  exact (word_endpoints m hm S p hS R).2 ⟨i.val,by simpa only [hlen] using i.isLt⟩ hall

theorem actual_cycle_estimates {m : ℕ} (hm : 0<m) (S : Finset ℕ) (p : Fin m → ℕ → ℝ)
    (hS : ∀ l∈S, 2≤l) (R : ℕ) :
    ∃ (n : ℕ) (e : Position S p R ≃ Fin (n+1)) (P : ClockInterval.Partition n (Fin m)),
      n+1=(word m S p R).length ∧
      (∀ i, (e i).val=start S p R i.1+i.2.val) ∧
      (∀ i, P.label (e i)=positionLabel S p R i) ∧
      (∀ j, (P.first j).val=start S p R j) ∧
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        let x := fun i : Fin (n+1) => normalizedRead S p R i.val
        let D : Space (Fin (n+1)) H →L[ℂ] Space (Fin (n+1)) H := ClockSubspace.projection P.label x
        IsStarProjection D ∧
        (∀ v, D v=v → ‖q x (finRotate (n+1)).symm v‖^2≤
          (6/(2:ℝ)^(3+3*R))*‖v‖^2) ∧
        (∀ v, q x (Equiv.refl _) v=0 → ‖v-D v‖^2≤
          (100*(n+1:ℝ)^2)*‖q x (finRotate (n+1)).symm v‖^2)) := by
  have hlen : (word m S p R).length-1+1=(word m S p R).length :=
    Nat.sub_add_cancel (show 1≤(word m S p R).length from
      lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩))
  refine ⟨(word m S p R).length-1,cycleEquiv hm S p R,cyclePartition hm S p R,hlen,
    cycleEquiv_index hm S p R,cyclePartition_label hm S p R,cyclePartition_first hm S p R,?_⟩
  intro H _ _ _
  have he := ClockInterval.interval_estimates (H:=H) (cyclePartition hm S p R)
    (fun i => normalizedRead S p R i.val)
    (fun i => (normalizedRead_bounds hm S p hS R i.val).1)
    (fun i => (normalizedRead_bounds hm S p hS R i.val).2)
    (3/(2:ℝ)^(3+3*R)) (1/25) (by norm_num)
    (fun j => by rw [cyclePartition_first]; exact start_normalized_deficit S p R j)
    (cycle_interior_deficit hm S p hS R)
  have ha : 2*(3/(2:ℝ)^(3+3*R))=6/(2:ℝ)^(3+3*R) := by ring
  have hb (t : ℝ) : 4*t^2/(1/25)=100*t^2 := by ring
  simpa only [ha,hb] using he

end SynchronousBinary.IntervalWord
