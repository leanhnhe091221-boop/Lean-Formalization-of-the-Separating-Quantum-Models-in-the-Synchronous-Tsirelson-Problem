/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/NormalizedHilbertSchmidt.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace

namespace SynchronousBinary.MatrixAnalysis

abbrev CMatrix (d : Nat) := Matrix (Fin d) (Fin d) ℂ

noncomputable def normalizedTrace {d : Nat} (A : CMatrix d) : ℂ := A.trace / d

end SynchronousBinary.MatrixAnalysis
