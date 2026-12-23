import SynchronousBinary.Matrix.Analysis.MatrixModel
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The matrix-approximable moment set is the actual closure of normalized
matrix-projection moments, and is compact for finitely many questions. -/
noncomputable section
namespace SynchronousBinary
variable {ι : Type*} [Fintype ι]

theorem matrixApproximable_iff_mem_closure (m : Moments ι) :
    MatrixApproximable m ↔ m ∈ closure {m : Moments ι | MatrixRealizable m} := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨m',hm',he⟩ := h ε hε
    refine ⟨m',hm', (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_⟩
    simpa only [Real.dist_eq] using he i j
  · intro h ε hε
    obtain ⟨m',hm',he⟩ := h ε hε
    exact ⟨m',hm',fun i j => by
      simpa only [Real.dist_eq] using (dist_pi_lt_iff hε).mp ((dist_pi_lt_iff hε).mp he i) j⟩

theorem matrixApproximable_set_eq_closure :
    {m : Moments ι | MatrixApproximable m} = closure {m : Moments ι | MatrixRealizable m} := by
  ext m
  exact matrixApproximable_iff_mem_closure m

theorem matrixApproximable_isClosed : IsClosed {m : Moments ι | MatrixApproximable m} := by
  rw [matrixApproximable_set_eq_closure]
  exact isClosed_closure

theorem matrixApproximable_isCompact : IsCompact {m : Moments ι | MatrixApproximable m} := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Moments ι) 1)).of_isClosed_subset
    matrixApproximable_isClosed
  intro m hm
  have ha := matrixApproximable_admissible m hm
  constructor
  · intro i j
    exact ha.2.1 i j
  · intro i j
    have h1 := ha.2.2.1 i j
    have h2 := ha.2.2.2 i i
    change m i j ≤ 1
    linarith

end SynchronousBinary
