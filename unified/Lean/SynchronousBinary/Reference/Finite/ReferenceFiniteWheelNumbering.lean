/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Finite/WheelNumbering.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Reference.Finite.ReferenceFiniteWheelSystem
import SynchronousBinary.Reference.Finite.ReferenceFiniteBlockNumbering

/-! Numbering wrappers use the proved total length without reducing concrete data. -/


namespace SynchronousBinary.Wheel.Family

open scoped BigOperators

variable {n : Nat} {V : Type*} (F : Family (Option (Fin n)) V)

def slotNumbering (L k : Nat) (h : F.totalLength = L) :
    (r : Option (Fin n)) × (Fin (F.size r) × Fin k) ≃ Fin (L * k) :=
  BlockNumbering.slotEquiv F.size L k h

theorem slotNumbering_val (L k : Nat) (h : F.totalLength = L)
    (r : Option (Fin n)) (j : Fin (F.size r)) (a : Fin k) :
    (F.slotNumbering L k h ⟨r, j, a⟩).val =
      k * (BlockNumbering.prefixSum F.size r + j.val) + a.val :=
  BlockNumbering.slotEquiv_val F.size L k h r j a

end SynchronousBinary.Wheel.Family
