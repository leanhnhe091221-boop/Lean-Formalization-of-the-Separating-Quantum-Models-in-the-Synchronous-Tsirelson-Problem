/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/MatrixUnitCompletionExpectation.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Matrix.Subalgebras.MatrixUnitCompletionAlgebra
import SynchronousBinary.Matrix.Projections.MatrixCornerCompletionExpectation

/-!
# Exact trace expectation onto the constructed matrix-unit completion
-/


namespace SynchronousBinary.MatrixAnalysis

open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

variable {d : Nat} [NeZero d] {μ : Type*} [Fintype μ] [DecidableEq μ]

theorem matrixUnitCompletionAlgebra_expectation (o : μ → μ) (W : μ → μ → CMatrix d)
    (hzero : ∀ i j, o i ≠ o j → W i j = 0)
    (hmul : ∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0)
    (hstar : ∀ i j, star (W i j) = W j i) (X : CMatrix d) :
    matrixTraceProjection (matrixUnitCompletionAlgebra o W hzero hmul hstar) X =
      matrixSubmoduleTraceProjection (matrixUnitSpan W) X + (1 - ∑ i, W i i) * X * (1 - ∑ i, W i i) :=
  matrixCornerCompletion_expectation (matrixUnitSpanAlgebra o W hzero hmul hstar) (∑ i, W i i)
    (matrixUnitSpan_diagonal_projection o W hzero hmul hstar) (matrixUnitSpan_diagonal_sum_mem W)
    (fun _ hX => matrixUnitSpan_diagonal_identity o W hzero hmul hX) X

end SynchronousBinary.MatrixAnalysis
