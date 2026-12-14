import SynchronousBinary.SixQuestionSeparation

/-! Unconditional solution to the independent six-input binary statement. -/
namespace SixVerification
open SynchronousBinary SynchronousBinary.QuantumCorrelations

theorem six_binary_separation :
    {p : Table (Fin 6) | p ∈ closure {q : Table (Fin 6) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 6) | CommutingRealizable p ∧ SynchronousTable p} :=
  six_question_synchronous_quantum_strict_subset
end SixVerification
