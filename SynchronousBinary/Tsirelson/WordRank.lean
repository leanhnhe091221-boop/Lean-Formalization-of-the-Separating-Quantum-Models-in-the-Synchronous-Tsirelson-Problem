import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The explicit eight-by-eight determinant in Appendix A.1. The matrix
is the one printed on page 50, with parameters indexing rows. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace SynchronousBinary.Tsirelson.Word
open Matrix

def momentJacobian : Matrix (Fin 8) (Fin 8) (ZMod 101) :=
  !![68,98,60,64,62,36,20,69;
     39,30,98,52,17,65,87,15;
     72,48,0,71,94,88,68,30;
     76,25,82,82,89,40,98,100;
     17,34,59,26,71,28,57,60;
     39,60,65,72,31,95,9,53;
     71,79,46,76,95,16,77,30;
     28,75,100,14,74,28,14,16]

private def lower : Matrix (Fin 8) (Fin 8) (ZMod 101) :=
  !![1,0,0,0,0,0,0,0;
     8,1,0,0,0,0,0,0;
     7,63,1,0,0,0,0,0;
     13,76,55,1,0,0,0,0;
     76,46,54,51,1,0,0,0;
     8,24,14,100,94,1,0,0;
     56,85,73,34,76,60,1,0;
     42,43,73,51,40,14,71,1]

private def upper : Matrix (Fin 8) (Fin 8) (ZMod 101) :=
  !![68,98,60,64,62,36,20,69;
     0,54,22,45,26,80,28,69;
     0,0,12,20,42,48,83,48;
     0,0,0,83,47,43,13,5;
     0,0,0,0,2,38,83,6;
     0,0,0,0,0,49,23,48;
     0,0,0,0,0,0,63,57;
     0,0,0,0,0,0,0,78]

private theorem factorization : momentJacobian = lower * upper := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem jacobian_det : momentJacobian.det = 4 := by
  have hL : lower.IsLowerTriangular := by
    change ∀ i j : Fin 8, i < j → lower i j = 0
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hU : upper.IsUpperTriangular := by
    change ∀ i j : Fin 8, j < i → upper i j = 0
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [factorization, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
    Matrix.det_of_isUpperTriangular hU, Fin.prod_univ_eight, Fin.prod_univ_eight]
  decide +kernel

theorem jacobian_nonsingular : momentJacobian.det ≠ 0 := by
  rw [jacobian_det]
  decide +kernel

end SynchronousBinary.Tsirelson.Word
