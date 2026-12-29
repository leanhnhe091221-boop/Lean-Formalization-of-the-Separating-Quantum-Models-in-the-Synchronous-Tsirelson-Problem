import SynchronousBinary.Tsirelson.PentagonalSpectrum
import SynchronousBinary.Tsirelson.ContrastScore

/-! The fixed diagonal similarity used in B.3. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

open Band

def rx := Real.sqrt (64/25)
theorem rx_pos : 0 < rx := by unfold rx; positivity
theorem rx_sq : rx^2 = 64/25 := Real.sq_sqrt (by norm_num)
def tx := Real.sqrt (96/25)
theorem tx_pos : 0 < tx := by unfold tx; positivity
theorem tx_sq : tx^2 = 96/25 := Real.sq_sqrt (by norm_num)

def wt : Fin 5 → ℝ := ![1,rx,rx*tx,rx*tx*tx,rx*tx*tx*rx]

theorem wt_pos (i : Fin 5) : 0 < wt i := by
  have h := rx_pos
  have h' := tx_pos
  fin_cases i <;> simp [wt] <;> positivity

def sim : Phys ≃ₐ[ℝ] Phys where
  toFun X := Matrix.of fun i j => wt i * X i j / wt j
  invFun X := Matrix.of fun i j => wt j * X i j / wt i
  left_inv X := by
    ext i j
    simp only [Matrix.of_apply]
    have hi := wt_pos i
    have hj := wt_pos j
    field_simp
  right_inv X := by
    ext i j
    simp only [Matrix.of_apply]
    have hi := wt_pos i
    have hj := wt_pos j
    field_simp
  map_add' X Y := by ext; simp [mul_add,add_div]
  map_mul' X Y := by
    ext i j
    simp only [Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    have hk := wt_pos k
    have hj := wt_pos j
    field_simp
  commutes' c := by
    ext i j
    rw [Algebra.algebraMap_eq_smul_one]
    have hi := wt_pos i
    by_cases h : i = j
    · subst j; simp; field_simp
    simp [h]

theorem sim_apply (X : Phys) (i j : Fin 5) : sim X i j = wt i * X i j / wt j := rfl

@[simp] theorem sim_diag (X : Phys) (i : Fin 5) : sim X i i = X i i := by
  rw [sim_apply]
  have hi := wt_pos i
  field_simp

@[simp] theorem sim_trace (X : Phys) : (sim X).trace = X.trace := by
  simp [Matrix.trace]

@[simp] theorem sim_diagonal (x : Fin 5 → ℝ) : sim (Matrix.diagonal x) = Matrix.diagonal x := by
  ext i j
  by_cases h : i = j
  · rw [h,sim_diag]
  simp [sim_apply,h]

theorem sim_D (u : Inputs) : sim (DPhys 2) = readMat u D := by
  unfold DPhys D
  rw [sim_diagonal,read_diag]
  congr 1
  funext i
  fin_cases i <;> norm_num [xPhys,Rigid.coord,bPhys,Rigid.size,eval_rat]

theorem sim_T (u : Inputs) : sim (TPhys 2) = readMat u T := by
  have hr := rx_pos
  have ht := tx_pos
  ext i j
  rw [sim_apply,TPhys_apply,read_apply]
  fin_cases i <;> fin_cases j
  all_goals norm_num [T,wt,Rigid.leftFlip,xPhys,Rigid.coord,bPhys,
    Rigid.size,eval_zero,eval_one,eval_rat,← show rx = Real.sqrt (64/25) from rfl,
    ← show tx = Real.sqrt (96/25) from rfl]
  all_goals try simp only [hr.ne',ht.ne',not_false_eq_true,and_self]
  all_goals try field_simp
  all_goals try nlinarith only [rx_sq,tx_sq]

theorem sim_R (u : Inputs) : sim (RPhys 2) = readMat u R := by
  have hr := rx_pos
  have ht := tx_pos
  ext i j
  rw [sim_apply,RPhys_apply,read_apply]
  fin_cases i <;> fin_cases j
  all_goals norm_num [R,wt,Rigid.rightFlip,xPhys,Rigid.coord,bPhys,
    Rigid.size,eval_zero,eval_one,eval_rat,← show rx = Real.sqrt (64/25) from rfl,
    ← show tx = Real.sqrt (96/25) from rfl]
  all_goals try simp only [hr.ne',ht.ne',not_false_eq_true,and_self]
  all_goals try field_simp
  all_goals try nlinarith only [rx_sq,tx_sq]

def coeffs (c : Edges) : Fin 6 → ℝ :=
  ![c 0 1,c 0 2,c 0 3,c 1 2,c 1 3,c 2 3]
theorem central_eval (u : Inputs) (i : Fin 6) : (central i).eval u = u.c i := rfl
variable {u : Inputs} {c : Edges}

theorem eval_lam (hc : u.c = coeffs c) : lam.eval u = leftEdge c := by
  simp [lam,c0,meanCross,leftEdge,eval_sub,eval_add,eval_mul,eval_rat,central_eval,hc,coeffs]
  ring

theorem eval_nu (hc : u.c = coeffs c) : nu.eval u = rightEdge c := by
  simp [nu,c0,meanCross,rightEdge,eval_sub,eval_add,eval_mul,eval_rat,central_eval,hc,coeffs]
  ring

theorem eval_p (hc : u.c = coeffs c) : p.eval u = leftCross c := by
  simp [p,leftCross,eval_sub,eval_add,eval_mul,eval_rat,central_eval,hc,coeffs]
  ring

theorem eval_q (hc : u.c = coeffs c) : q.eval u = rightCross c := by
  simp [q,rightCross,eval_sub,eval_add,eval_mul,eval_rat,central_eval,hc,coeffs]
  ring

theorem eval_h (hc : u.c = coeffs c) : h.eval u = mixedCross c := by
  simp [h,mixedCross,eval_sub,eval_add,eval_mul,eval_rat,central_eval,hc,coeffs]
  ring

theorem sim_V (hc : u.c = coeffs c) :
    sim (leftCross c • TPhys 2 + rightCross c • RPhys 2) = readMat u V := by
  rw [V,read_add,read_times,read_times,eval_p hc,eval_q hc,
    map_add,map_smul,map_smul,sim_T u,sim_R u]

def raw : Mat :=
  times lam D - times ((lam + nu) * rat 5 8) (mul D D) +
    V - times (h * rat 5 8) (mul T R + mul R T)

theorem five_b : bPhys 2 = 4/5 := by norm_num [bPhys,Rigid.size]

theorem sim_K (hc : u.c = coeffs c) : sim (KPhys 2 c) = readMat u raw := by
  unfold raw KPhys Response.multiplier
  simp only [read_sub,read_add,read_times,read_mul,eval_mul,eval_add,eval_rat,eval_lam hc,
    eval_nu hc,eval_h hc,←sim_V hc,map_sub,map_add,map_mul,map_smul,sim_D u,sim_T u,sim_R u,five_b]
  push_cast
  module

def centeredK (c : Edges) : Phys :=
  KPhys 2 c - ((KPhys 2 c).trace/5) • (1 : Phys)

theorem sim_centeredK (hc : u.c = coeffs c) : sim (centeredK c) = realK u := by
  change sim (centeredK c) = readMat u (raw - scalar (tr raw * rat 1 5))
  rw [centeredK,map_sub,map_smul,map_one,read_sub,read_scalar,eval_mul,eval_rat,read_trace,
    ←sim_K hc,sim_trace]
  push_cast
  rw [← div_eq_mul_one_div]
