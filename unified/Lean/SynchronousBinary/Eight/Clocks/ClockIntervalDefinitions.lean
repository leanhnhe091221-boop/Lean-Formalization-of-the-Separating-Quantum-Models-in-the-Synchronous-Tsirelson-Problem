import SynchronousBinary.Eight.Clocks.ClockSubspaceDefinitions
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Fin

/-! A partition of a finite cycle into consecutive nonempty intervals, cut at an interval start. -/
namespace SynchronousBinary.ClockInterval

structure Partition (n : ℕ) (J : Type*) where
  label : Fin (n+1) → J
  first : J → Fin (n+1)
  label_first : ∀ j, label (first j)=j
  first_le : ∀ i, first (label i) ≤ i
  interval_label : ∀ i r, first (label i) ≤ r → r ≤ i → label r=label i

end SynchronousBinary.ClockInterval
