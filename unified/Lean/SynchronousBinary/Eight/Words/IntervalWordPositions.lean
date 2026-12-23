import SynchronousBinary.Eight.Words.IntervalWordPositionDefinitions
import SynchronousBinary.Eight.Words.IntervalWordMarkers
import SynchronousBinary.Eight.Words.BinaryWordIntervals

/-! Actual interval starts and internal positions in the constructed word. -/
namespace SynchronousBinary.IntervalWord
open BinaryWord

theorem start_lt {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    start S p R j<(word m S p R).length := by
  let L := List.ofFn (fun i : Fin m => interval S (p i) R (i.val == 0))
  have hj : j.val<L.length := by simp [L]
  have hpos : 0<(L.get ⟨j.val,hj⟩).length := by
    simpa [L] using interval_length_pos S (p j) R (j.val == 0)
  exact flatten_start_lt L ⟨j.val,hj⟩ hpos

theorem rotation_at_start {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    ∃ t, (word m S p R).rotate (start S p R j)=interval S (p j) R (j.val == 0)++t := by
  let L := List.ofFn (fun i : Fin m => interval S (p i) R (i.val == 0))
  have hj : j.val<L.length := by simp [L]
  simpa [L,word,start] using flatten_rotation_at L ⟨j.val,hj⟩

theorem rotation_off_starts {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ)
    (hS : ∀ l∈S, 2≤l) (i : ℕ) (hi : i<(word m S p R).length)
    (hs : ∀ j : Fin m, i≠start S p R j) : NonmarkerHead ((word m S p R).rotate i) := by
  let L := List.ofFn (fun j : Fin m => interval S (p j) R (j.val == 0))
  refine flatten_rotation_noninitial L ?_ i hi ?_
  · intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨interval_head_tail S (p j) R _,interval_tail_isolated S (p j) R _ hS⟩
  · intro j
    have hj : j.val<m := by simpa [L] using j.isLt
    exact hs ⟨j.val,hj⟩

end SynchronousBinary.IntervalWord
