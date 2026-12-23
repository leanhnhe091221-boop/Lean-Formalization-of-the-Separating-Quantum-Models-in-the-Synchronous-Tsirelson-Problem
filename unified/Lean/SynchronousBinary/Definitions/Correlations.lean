import SynchronousBinary.Definitions.FiniteTensorStrategy
import SynchronousBinary.Definitions.CommutingModel

/-!
# Synchronous binary correlations

The answers in `Table (Fin n)` are Bool. These are the physical predicates
of the original project. Synchrony is imposed after taking the closure
of all finite tensor tables in the definition of Cqaˢ.
-/
namespace SynchronousBinary
open QuantumCorrelations

/-- Finite-dimensional tensor-product strategies. -/
def synchronousQuantum (n : ℕ) : Set (Table (Fin n)) :=
  {p | FiniteTensorRealizable p ∧ SynchronousTable p}

/-- The synchronous slice of the closure of all finite tensor tables. -/
def synchronousQuantumApproximate (n : ℕ) : Set (Table (Fin n)) :=
  {p | p ∈ closure {q : Table (Fin n) | FiniteTensorRealizable q} ∧ SynchronousTable p}

/-- Commuting-operator strategies. -/
def synchronousCommuting (n : ℕ) : Set (Table (Fin n)) :=
  {p | CommutingRealizable p ∧ SynchronousTable p}

scoped notation "Cqˢ" => synchronousQuantum
scoped notation "Cqaˢ" => synchronousQuantumApproximate
scoped notation "Cqcˢ" => synchronousCommuting

end SynchronousBinary
