import SynchronousBinary.Shared.Traces.NormalCommutingMomentCorrespondence
import SynchronousBinary.Shared.Correlations.QuantumClosureSynchronousApproximation

/-! The moment formulation of the six-question problem. The two sets here use the
same physical models as `eight_question_synchronous_quantum_strict_subset`.
In particular, synchrony is imposed *after* closing the finite tensor set. -/
noncomputable section
namespace SynchronousBinary.Six
open QuantumCorrelations

abbrev qa (ι : Type) : Set (Table ι) :=
  {p | p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p}

abbrev qc (ι : Type) : Set (Table ι) :=
  {p | CommutingRealizable p ∧ SynchronousTable p}

theorem qa_subset_qc (ι : Type) : qa ι ⊆ qc ι :=
  fun _ h => ⟨quantum_closure_commuting_realizable h.1 h.2.synchronous, h.2⟩

theorem equality_iff_all_moments (ι : Type) [Fintype ι] :
    qa ι = qc ι ↔ ∀ m ∈ normalTracialMomentSet ι, MatrixApproximable m := by
  constructor
  · intro heq m hm
    have hs := normal_moments_commuting_table hm
    have h : binaryTable m ∈ qa ι := heq.symm ▸ hs
    exact quantum_closure_matrixApproximable h.1 hs.2.synchronous
  · intro h
    apply Set.Subset.antisymm (qa_subset_qc ι)
    rintro p ⟨hp, hs⟩
    have hm := h _ (commuting_synchronous_normal_moments hp hs.synchronous)
    exact ⟨binaryTable_reconstruct p hs ▸ matrixApproximable_mem_quantum_closure hm, hs⟩

/-- The remaining mathematical task is existence of a *six*-projection obstruction;
restricting an eight-question witness to six questions does not supply one. -/
theorem six_strict_iff_exists_nonapproximable :
    qa (Fin 6) ⊂ qc (Fin 6) ↔
      ∃ m : Moments (Fin 6), Nonempty (NormalTracialRealization m) ∧ ¬ MatrixApproximable m := by
  rw [Set.ssubset_iff_subset_ne, and_iff_right (qa_subset_qc _), ne_eq,
    equality_iff_all_moments]
  push Not
  rfl

end SynchronousBinary.Six
