import SynchronousBinary.NormalTracialMomentDefinitions
import SynchronousBinary.CommutingRealizableDefinitions
import SynchronousBinary.FiniteTensorStrategyDefinitions

/-! Common definitions for §§1–3. The closure is taken before imposing synchrony.
The exact model allows arbitrary central weights. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open QuantumCorrelations

abbrev D (n : ℕ) := normalTracialMomentSet (Fin n)
abbrev Dfin (n : ℕ) := finiteNormalTracialMomentSet (Fin n)

def E (n : ℕ) : Prop := ∀ m : Moments (Fin n), m ∈ D n → MatrixApproximable m
def Exact (n : ℕ) : Prop := D n ⊆ Dfin n

def Sync {n : ℕ} (p : Table (Fin n)) : Prop :=
  ∀ i a b, a ≠ b → p i i a b = 0

def Cq (n : ℕ) : Set (Table (Fin n)) :=
  {p | FiniteTensorRealizable p ∧ Sync p}

def Cqa (n : ℕ) : Set (Table (Fin n)) :=
  {p | p ∈ closure {q : Table (Fin n) | FiniteTensorRealizable q} ∧ Sync p}

def Cqc (n : ℕ) : Set (Table (Fin n)) :=
  {p | CommutingRealizable p ∧ Sync p}

end SynchronousBinary.Tsirelson
