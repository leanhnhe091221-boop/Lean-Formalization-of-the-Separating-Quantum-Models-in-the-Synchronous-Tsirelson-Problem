import SynchronousBinary.Shared.Traces.VonNeumannRectMatrix
import SynchronousBinary.Eight.Clocks.ClockSubspaceIsometry
import SynchronousBinary.Eight.Clocks.ClockScalarDefinitions
import SynchronousBinary.Shared.Analysis.ScalarMatrixEmbedding

/-! The scalar clock matrices and partition columns act as the actual clock
operators used in the interval and supported-replacement estimates. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockTrace
open Matrix HilbertMatrix MatrixSpectral
variable {I J H : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem represented_clock_q (N : VonNeumannAlgebra H) (x : I → ℝ) (π : I ≃ I) :
    (amplificationEquiv N (scalarEmbedding (ClockScalar.q x π))).val=
      (ClockCoordinates.q x π : Space (I ⊕ I) H →L[ℂ] Space (I ⊕ I) H) := by
  change ofMatrix (fun i j => (scalarEmbedding (A := N.toStarSubalgebra) (ClockScalar.q x π) i j : H →L[ℂ] H))=_
  ext u r
  rw [ofMatrix_apply]
  cases r <;>
    simp [scalarEmbedding_apply,ClockScalar.q,ClockScalar.plane,
      Fintype.sum_sum_type,ClockCoordinates.q,ClockCoordinates.projection,
      ClockCoordinates.column_left,ClockCoordinates.column_right,ClockCoordinates.row_apply,
      ←π.symm_apply_eq,ClockScalar.c,ClockScalar.s,ClockCoordinates.c,ClockCoordinates.s,
      smul_add,smul_smul,pow_two,mul_comm]

omit [DecidableEq I] in
theorem represented_partition_columns (N : VonNeumannAlgebra H) (p : I → J) (x : I → ℝ) :
    representedRect N (ClockPartition.columns p x)=
      (ClockSubspace.embedding p x : Space J H →L[ℂ] Space (I ⊕ I) H) := by
  ext v r
  change ofRectMatrix _ v r=_
  rw [ofRectMatrix_apply]
  simp [ClockPartition.columns,ClockSubspace.embedding_apply,
    apply_ite,ite_apply]

theorem represented_partition_projection (N : VonNeumannAlgebra H) (p : I → J) (x : I → ℝ) :
    (amplificationEquiv N (ClockPartition.compression p x (1 : Matrix J J N.toStarSubalgebra))).val=
      (ClockSubspace.projection p x : Space (I ⊕ I) H →L[ℂ] Space (I ⊕ I) H) := by
  rw [←representedRect_square,ClockPartition.compression,Matrix.mul_one,
    representedRect_mul,representedRect_adjoint,represented_partition_columns]
  rfl

theorem represented_partition_compression (N : VonNeumannAlgebra H) (p : I → J) (x : I → ℝ)
    (g : Matrix J J N.toStarSubalgebra) :
    (amplificationEquiv N (ClockPartition.compression p x g)).val=
      (ClockSubspace.embedding p x).comp
        ((amplificationEquiv N g).val.comp (ClockSubspace.embedding p x).adjoint) := by
  rw [←representedRect_square,ClockPartition.compression,representedRect_mul,
    representedRect_mul,representedRect_adjoint,represented_partition_columns,representedRect_square,
    ContinuousLinearMap.comp_assoc]

end SynchronousBinary.ClockTrace
