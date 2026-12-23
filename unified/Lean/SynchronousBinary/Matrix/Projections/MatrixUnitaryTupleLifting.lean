/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/MatrixUnitaryTupleLifting.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Matrix.Projections.MatrixUnitaryLifting
import SynchronousBinary.Matrix.Subalgebras.MatrixMarkovCommutant

/-! Exact coordinate unitary representatives for a tuple in the genuine tracial quotient. -/


namespace SynchronousBinary.MatrixAnalysis

open Filter

theorem exists_matrixTuple_unitary_lift {ι : Type*} (dims : ι → Nat) (hd : ∀ i, 0 < dims i)
    (L : Filter ι) {h : Nat} (u : Fin h → unitary (MatrixTracialQuotient dims L)) :
    ∃ V : (i : ι) → Fin h → UnitaryMatrix (dims i),
      ∀ j, matrixTupleClass dims V L j = (u j).val := by
  choose V hV using fun j => exists_matrixQuotient_unitary_lift dims hd L (u j)
  exact ⟨fun i j => V j i, hV⟩

end SynchronousBinary.MatrixAnalysis
