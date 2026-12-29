import SynchronousBinary.Tsirelson.WordPositions
import SynchronousBinary.Definitions

/-! Position scores on matrices of moments. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset

variable {ι : Type*}

/-- The legal positions of the exceptional letter. -/
abbrev Pos (m : ι → ℕ) := Σ i, Fin (m i + 1)

/-- The score (10.9). Each pair of distinct positions is counted once. -/
def posScore [Fintype ι] [LinearOrder ι] (m : ι → ℕ) (C : ι → ι → ℝ)
    (t : ι → ℝ) (f : Pos m → ℝ) (M : Moments (Pos m)) : ℝ :=
  ∑ u, (f u * M u u + ∑ v,
    (if u.2.val = v.2.val then if u.1 < v.1 then C u.1 v.1 else 0
     else if v.2.val < u.2.val then t u.1 else 0) * M u v)

end SynchronousBinary.Tsirelson.Word
