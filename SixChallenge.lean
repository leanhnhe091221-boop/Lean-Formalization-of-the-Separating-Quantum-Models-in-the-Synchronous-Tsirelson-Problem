import SynchronousBinary.SixQuestionSeparation

/-! Independent physical statement for the six-question Comparator. The
reference proof uses the witness and the inclusion, so this interface can be
checked without adding any new axiom or unfinished declaration. -/
namespace SixVerification
open SynchronousBinary SynchronousBinary.QuantumCorrelations

theorem six_binary_separation :
    {p : Table (Fin 6) | p ∈ closure {q : Table (Fin 6) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 6) | CommutingRealizable p ∧ SynchronousTable p} := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨Six.qa_subset_qc _, ?_⟩
  intro eq
  obtain ⟨p,comm,sync,notFin⟩ := exists_six_synchronous_separation
  have hp : p ∈ {p : Table (Fin 6) | CommutingRealizable p ∧ SynchronousTable p} := ⟨comm,sync⟩
  rw [←eq] at hp
  exact notFin hp.1
end SixVerification
