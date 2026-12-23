import SynchronousBinary.Eight.Words.IntervalWordDefinitions

/-! The actual initial index of each interval in the concatenated word. -/
noncomputable section
namespace SynchronousBinary.IntervalWord

def start {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) : ℕ :=
  ((List.ofFn (fun i : Fin m => interval S (p i) R (i.val == 0))).take j.val).flatten.length

end SynchronousBinary.IntervalWord
