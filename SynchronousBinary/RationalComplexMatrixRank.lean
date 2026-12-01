import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic

/-! Rational matrices have the same rank over the rationals and complexes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary
open Matrix
open scoped ComplexOrder

theorem square_matrix_rank_map {K L n : Type*} [Field K] [Field L]
    [Fintype n] [DecidableEq n] (f : K →+* L) (M : Matrix n n K) :
    (M.map f).rank = M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, he⟩ := Matrix.exists_rank_normal_form M
  have hV' : IsUnit (V.map f) := hV.map f.mapMatrix
  have hU' : IsUnit (U.map f) := hU.map f.mapMatrix
  calc
    (M.map f).rank = ((V * M * U).map f).rank := by
      rw [Matrix.map_mul, Matrix.map_mul,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU'),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV')]
    _ = (V * M * U).rank := by
      rw [he]
      simp only [← Matrix.submatrix_map, Matrix.rank_submatrix]
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
        Matrix.diagonal_map (map_zero f), Matrix.rank_diagonal, Matrix.rank_diagonal]
      simp only [ne_eq, map_eq_zero_iff f f.injective]
    _ = M.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV)]

theorem rational_complex_matrix_rank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℚ) :
    (M.map (algebraMap ℚ ℂ)).rank = M.rank := by
  have hstar : (M.map (algebraMap ℚ ℂ)).conjTranspose =
      M.transpose.map (algebraMap ℚ ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  calc
    (M.map (algebraMap ℚ ℂ)).rank =
        ((M.transpose * M).map (algebraMap ℚ ℂ)).rank := by
      rw [Matrix.map_mul, ← hstar, Matrix.rank_conjTranspose_mul_self]
    _ = (M.transpose * M).rank := square_matrix_rank_map _ _
    _ = M.rank := Matrix.rank_transpose_mul_self M

end SynchronousBinary
