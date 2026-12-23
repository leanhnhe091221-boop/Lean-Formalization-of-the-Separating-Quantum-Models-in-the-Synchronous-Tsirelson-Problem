/- Adapted from https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/blob/216c052eafb48cc89ef2c7d7061800b18962d72c/ThomGame/Analysis/MatrixProjectionFinFrame.lean
   Ported to the project's pinned Lean/mathlib; original proof structure retained. -/
import SynchronousBinary.Matrix.Projections.MatrixProjectionFrames
import SynchronousBinary.Matrix.Subalgebras.MatrixStinespringReindex

/-!
# Fin-indexed orthonormal frames for actual projection ranges

The column count is exactly the rank of the projection, including rank zero.
-/


namespace SynchronousBinary.MatrixAnalysis

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixProjectionFinFrame {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    Matrix ι (Fin P.rank) ℂ := by
  classical
  exact Matrix.reindex (Equiv.refl ι)
    (Fintype.equivFinOfCardEq hP.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs.symm)
    (matrixProjectionFrame hP)

theorem matrixProjectionFinFrame_initial {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    (matrixProjectionFinFrame hP)ᴴ * matrixProjectionFinFrame hP = 1 := by
  classical
  rw [matrixProjectionFinFrame, Matrix.conjTranspose_reindex, matrixReindex_mul,
    matrixProjectionFrame_initial]
  exact Matrix.submatrix_one _ (Equiv.injective _)

theorem matrixProjectionFinFrame_final {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixProjectionFinFrame hP * (matrixProjectionFinFrame hP)ᴴ = P := by
  classical
  rw [matrixProjectionFinFrame, Matrix.conjTranspose_reindex, matrixReindex_mul,
    matrixProjectionFrame_final]
  rfl

end SynchronousBinary.MatrixAnalysis
