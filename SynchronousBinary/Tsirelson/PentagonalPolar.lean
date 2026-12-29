import SynchronousBinary.Tsirelson.PentagonalMotion
import SynchronousBinary.Tsirelson.DualCycle

/-! Polarization in §§16.1 and B.3. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB


variable (u : Inputs)

def commR (X Y : Phys) : Phys := X*Y - Y*X

def hess (X Y : Phys) : ℝ :=
  let J := moveJ u X
  let L := moveJ u Y
  let A := commR J (readMat u T)
  let B := commR L (readMat u T)
  let Z := commR J (commR L (readMat u D) + two.eval u • moveP Y)
  lam.eval u * (moveP X * moveP Y).trace + nu.eval u * (moveQ X * moveQ Y).trace +
    two.eval u * ((p.eval u • (moveT (moveP X) + A) + q.eval u • moveR (moveQ X)) * Y).trace +
    ((readMat u V - realK u) * Z).trace +
    h.eval u * ((commR J B * readMat u R).trace +
      two.eval u * (commR J (moveT (moveP Y)) * readMat u R).trace +
      two.eval u * (A * moveR (moveQ Y)).trace)

theorem read_second (X : Mat) :
    (second X).eval u = hess u (readMat u X) (readMat u X) := by
  change (lam * tr (mul (partP X) (partP X)) + nu * tr (mul (partQ X) (partQ X)) +
    two * tr (mul (times p (derivativeT (partP X) + bracket (partJ X) T) +
      times q (derivativeR (partQ X))) X) +
    tr (mul (V - multiplier) (bracket (partJ X) (bracket (partJ X) D + times two (partP X)))) +
    h * (tr (mul (bracket (partJ X) (bracket (partJ X) T)) R) +
      two * tr (mul (bracket (partJ X) (derivativeT (partP X))) R) +
      two * tr (mul (bracket (partJ X) T) (derivativeR (partQ X))))).eval u = _
  simp only [eval_add,eval_mul,read_trace,read_mul,read_bracket,read_add,read_sub,read_times,
    read_derivativeT,read_derivativeR,read_partP,read_partQ,read_partJ,read_multiplier,hess,commR]

theorem hess_sub_left (X Y Z : Phys) :
    hess u (X-Y) Z = hess u X Z - hess u Y Z := by
  simp only [hess,commR,map_sub,smul_sub,smul_add,sub_mul,mul_sub,add_mul,mul_add,
    Matrix.trace_sub,Matrix.trace_add]
  ring

theorem hess_sub_right (X Y Z : Phys) :
    hess u Z (X-Y) = hess u Z X - hess u Z Y := by
  simp only [hess,commR,map_sub,smul_sub,smul_add,sub_mul,mul_sub,add_mul,mul_add,
    Matrix.trace_sub,Matrix.trace_add]
  ring

theorem hess_add_left (X Y Z : Phys) :
    hess u (X+Y) Z = hess u X Z + hess u Y Z := by
  rw [← sub_eq_iff_eq_add,←hess_sub_left,add_sub_cancel_right]

theorem hess_add_right (X Y Z : Phys) :
    hess u Z (X+Y) = hess u Z X + hess u Z Y := by
  rw [← sub_eq_iff_eq_add,←hess_sub_right,add_sub_cancel_right]

def centerE (i : Fin 5) : Phys := spectral u (order i) - (1/5:ℝ) • (1 : Phys)

def polarization (X Y : Phys) : ℝ := (hess u X Y + hess u Y X) / 2

theorem polarization_eq (X Y : Phys) :
    polarization u X Y = (hess u (X+Y) (X+Y) - hess u (X-Y) (X-Y))/4 := by
  simp only [polarization,hess_add_left,hess_add_right,hess_sub_left,hess_sub_right]
  ring

def polar (i j : Fin 5) : ℝ := polarization u (centerE u i) (centerE u j)

theorem polar_symm (i j : Fin 5) : polar u i j = polar u j i := by
  unfold polar polarization
  rw [add_comm]

theorem polar_edge (i j : Fin 5) :
    Dual.diff (polar u) i j = polarization u (readMat u (edge i)) (readMat u (edge j)) := by
  have he (k : Fin 5) : readMat u (edge k) = centerE u k - centerE u (k+1) := by
    rw [read_edge,centerE,centerE,sub_sub_sub_cancel_right]
  simp only [Dual.diff, polar, polarization, he, hess_sub_left, hess_sub_right]
  ring

theorem polar_diff (i : Fin 5) : Dual.diff (polar u) i (i+2) = (mixed i).eval u := by
  rw [polar_edge,polarization_eq]
  simp only [mixed,eval_mul,eval_sub,read_second,read_add,read_sub,eval_rat]
  norm_num
  ring

theorem polar_negative (i : Fin 5) : Dual.diff (polar u) i (i+2) < -(67/1000) := by
  rw [polar_diff]
  exact mixed_negative u i

end SynchronousBinary.Tsirelson.AppendixB
