import SynchronousBinary.Shared.Correlations.QuantumClosureMatrixMoments
import SynchronousBinary.Shared.Correlations.QuantumClosureWordCompactness
import SynchronousBinary.Shared.Correlations.QuantumClosureWordInput
import SynchronousBinary.Matrix.Estimates.MatrixTensorRealization
import SynchronousBinary.Shared.Correlations.Approximation

/-! The full synchronous quantum-closure/matrix-moment correspondence for any finite question set. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem quantum_closure_reconstruction {p : Table ι}
    (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) : p=binaryTable (tableMoments p) := by
  have he := closure_minimal (fun _ hq => finiteTensorRealizable_word_witness hq)
    compatibleWordTable_exists_isClosed hp
  rcases he with ⟨f,hf⟩
  have ht := (hf.synchronous hs).2
  rw [ht]
  rfl

theorem quantum_closure_synchronous_approximation {p : Table ι}
    (hp : p ∈ closure {q : Table ι | FiniteTensorRealizable q})
    (hs : ∀ i a b, a≠b → p i i a b=0) (ε : ℝ) (hε : 0<ε) :
    ∃ q : Table ι, FiniteTensorRealizable q ∧ SynchronousTable q ∧
      ∀ i j a b, |p i j a b-q i j a b|<ε := by
  have hm := quantum_closure_matrixApproximable hp hs
  have h := (binaryTable_approximation_iff _).mp hm ε hε
  rcases h with ⟨m,hm,he⟩
  refine ⟨binaryTable m,matrixRealizable_finiteTensor m hm,matrixRealizable_synchronous m hm,?_⟩
  rw [quantum_closure_reconstruction hp hs]
  exact he

theorem matrixApproximable_mem_quantum_closure {m : Moments ι} (hm : MatrixApproximable m) :
    binaryTable m ∈ closure {p : Table ι | FiniteTensorRealizable p} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn,he⟩ := (binaryTable_approximation_iff m).mp hm ε hε
  refine ⟨binaryTable n,matrixRealizable_finiteTensor n hn,
    (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j =>
    (dist_pi_lt_iff hε).mpr fun a => (dist_pi_lt_iff hε).mpr fun b => ?_⟩
  simpa only [Real.dist_eq] using he i j a b

theorem synchronous_quantum_closure_iff_matrix_moments (p : Table ι) :
    (p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧
      ∀ i a b, a≠b → p i i a b=0) ↔
    ∃ m : Moments ι, MatrixApproximable m ∧ p=binaryTable m := by
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨tableMoments p,quantum_closure_matrixApproximable hp hs,quantum_closure_reconstruction hp hs⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨matrixApproximable_mem_quantum_closure hm,(matrixApproximable_synchronous m hm).synchronous⟩

theorem synchronous_quantum_closure_eq_matrix_closure :
    {p : Table ι | p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p}=
    binaryTable '' closure {m : Moments ι | MatrixRealizable m} := by
  ext p
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨tableMoments p,(matrixApproximable_iff_mem_closure _).mp
      (quantum_closure_matrixApproximable hp hs.synchronous),
      (quantum_closure_reconstruction hp hs.synchronous).symm⟩
  · rintro ⟨m,hm,rfl⟩
    have h := (matrixApproximable_iff_mem_closure m).mpr hm
    exact ⟨matrixApproximable_mem_quantum_closure h,matrixApproximable_synchronous m h⟩

theorem synchronous_quantum_closure_moment_bijection :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p}
      (closure {m : Moments ι | MatrixRealizable m}) := by
  refine ⟨?_,?_,?_⟩
  · rintro p ⟨hp,hs⟩
    exact (matrixApproximable_iff_mem_closure _).mp
      (quantum_closure_matrixApproximable hp hs.synchronous)
  · intro p hp q hq he
    rw [←binaryTable_reconstruct p hp.2,←binaryTable_reconstruct q hq.2,he]
  · intro m hm
    have h := (matrixApproximable_iff_mem_closure m).mpr hm
    exact ⟨binaryTable m,⟨matrixApproximable_mem_quantum_closure h,matrixApproximable_synchronous m h⟩,rfl⟩

end SynchronousBinary.QuantumCorrelations
