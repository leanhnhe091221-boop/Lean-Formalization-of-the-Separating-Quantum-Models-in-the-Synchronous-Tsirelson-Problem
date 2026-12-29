import SynchronousBinary.Tsirelson.PentagonalValues
import Mathlib.Tactic.Module

/-! First variations in alternating pair coordinates. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB


def pushP (X : Phys) : Fin 5 → ℝ :=
  let b := X 0 0 + X 1 1
  let d := b + X 2 2 + X 3 3
  ![0,b,-b,d,-d]

def pushQ (X : Phys) : Fin 5 → ℝ :=
  let a := X 0 0
  let c := a + X 1 1 + X 2 2
  ![a,-a,c,-c,0]

def pushT (X : Phys) : Phys :=
  let a := 10/96 * X 1 1
  let b := -30/64 * X 3 3
  !![0,0,0,0,0; 0,0,a,0,0; 0,a*(96/25),0,0,0; 0,0,0,0,b; 0,0,0,b*(64/25),0]

def pushR (X : Phys) : Phys :=
  let a := 30/64 * X 0 0
  let b := -10/96 * X 2 2
  !![0,a,0,0,0; a*(64/25),0,0,0,0; 0,0,0,b,0; 0,0,b*(96/25),0,0; 0,0,0,0,0]

def moveP : Phys →ₗ[ℝ] Phys where
  toFun X := Matrix.diagonal (pushP X)
  map_add' := by
    intros X Y
    rw [Matrix.diagonal_add]; congr 1; funext i; fin_cases i
    all_goals simp [pushP] <;> ring
  map_smul' := by
    intros c X
    simp only [RingHom.id_apply, ← Matrix.diagonal_smul]; congr 1; funext i; fin_cases i
    all_goals simp [pushP] <;> ring

def moveQ : Phys →ₗ[ℝ] Phys where
  toFun X := Matrix.diagonal (pushQ X)
  map_add' := by
    intros X Y
    rw [Matrix.diagonal_add]; congr 1; funext i; fin_cases i
    all_goals simp [pushQ] <;> ring
  map_smul' := by
    intros c X
    simp only [RingHom.id_apply, ← Matrix.diagonal_smul]; congr 1; funext i; fin_cases i
    all_goals simp [pushQ] <;> ring

def moveT : Phys →ₗ[ℝ] Phys where
  toFun X := pushT X
  map_add' := by
    intros X Y
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [pushT] <;> ring
  map_smul' := by
    intros c X
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [pushT] <;> ring

def moveR : Phys →ₗ[ℝ] Phys where
  toFun X := pushR X
  map_add' := by
    intros X Y
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [pushR] <;> ring
  map_smul' := by
    intros c X
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [pushR] <;> ring

variable (u : Inputs)

def moveJ : Phys →ₗ[ℝ] Phys where
  toFun X := Matrix.of fun i j => readMat u gap i j * X i j
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

def partP (X : Mat) : Mat :=
  let b := X 0 0 + X 1 1
  let d := b + X 2 2 + X 3 3
  diag ![0,b,-b,d,-d]
def partQ (X : Mat) : Mat :=
  let a := X 0 0
  let c := a + X 1 1 + X 2 2
  diag ![a,-a,c,-c,0]
def partJ (X : Mat) : Mat := fun i j => gap i j * X i j
theorem read_partJ (X : Mat) : readMat u (partJ X) = moveJ u (readMat u X) := rfl

theorem read_partP (X : Mat) : readMat u (partP X) = moveP (readMat u X) := by
  simp only [partP,read_diag]
  change _ = Matrix.diagonal (pushP (readMat u X))
  congr 1
  funext i; fin_cases i <;> simp [pushP,eval_neg,eval_add,eval_zero,read_apply]
theorem read_partQ (X : Mat) : readMat u (partQ X) = moveQ (readMat u X) := by
  simp only [partQ,read_diag]
  change _ = Matrix.diagonal (pushQ (readMat u X))
  congr 1
  funext i; fin_cases i <;> simp [pushQ,eval_neg,eval_add,eval_zero,read_apply]

private theorem t21 : T 2 1 = rat 96 25 := rfl
private theorem t43 : T 4 3 = rat 64 25 := rfl
private theorem r10 : R 1 0 = rat 64 25 := rfl
private theorem r32 : R 3 2 = rat 96 25 := rfl

theorem read_derivativeT (X : Mat) :
    readMat u (derivativeT X) = moveT (readMat u X) := by
  change _ = pushT (readMat u X)
  ext i j; fin_cases i <;> fin_cases j
  all_goals norm_num [read_apply,derivativeT,pushT,t21,t43,eval_mul,eval_rat,eval_zero]
theorem read_derivativeR (X : Mat) :
    readMat u (derivativeR X) = moveR (readMat u X) := by
  change _ = pushR (readMat u X)
  ext i j; fin_cases i <;> fin_cases j
  all_goals norm_num [read_apply,derivativeR,pushR,r10,r32,eval_mul,eval_rat,eval_zero]

end SynchronousBinary.Tsirelson.AppendixB
