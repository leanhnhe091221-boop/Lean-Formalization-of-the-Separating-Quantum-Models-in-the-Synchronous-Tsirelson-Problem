import SynchronousBinary.Tsirelson.BandInterface

/-! Unordered pairs are evaluated by symmetrizing the two possible
placements of their rank-one projections in (13.5). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Response Matrix Filter Topology
variable {n d : ℕ}
set_option maxHeartbeats 1200000

def Param.raw (z : Param) (n : ℕ) (X Y : Mat (2*n+1)) :=
  let D := DPhys n
  let T := TPhys n
  let R := RPhys n
  let JX := chainJ D X
  let JY := chainJ D Y
  let TX := rootT D T X
  let TY := rootT D T Y
  let RY := rootR (bPhys n) D R Y
  z.lam * trace (chainP X * chainP Y) + z.nu * trace (chainQ X * chainQ Y) -
    trace ((z.K n - (z.p • T + z.q • R)) * bracket JX (chainP Y - chainQ Y)) +
    (z.p * trace (X * bracket JY T) - z.q * trace (X * bracket JY R) -
      z.h * trace (bracket JX T * bracket JY R)) +
    (z.p * trace (X * (TY+TY)) + z.q * trace (X * (RY+RY)) -
      2*z.h * trace (TX * bracket JY R) + 2*z.h * trace (bracket JX T * RY))

def Param.polar (z : Param) (n : ℕ) (X Y : Mat (2*n+1)) :=
  (z.raw n X Y + z.raw n Y X)/2

def Param.form (z : Param) (n : ℕ) (v : Family (2*n+1)) : Response.Data (2*n+1) :=
  fun i j => z.polar n (vecMulVec (v i) (v i)) (vecMulVec (v j) (v j))


theorem p_sub (X Y : Mat d) : chainP (X-Y) = chainP X - chainP Y := by
  ext i j
  by_cases he : i = j
  · subst j
    simp only [chainP,diagonal_apply_eq,Matrix.sub_apply,Finset.sum_sub_distrib]
    split <;> ring
  · simp [chainP,he]

theorem q_sub (X Y : Mat d) : chainQ (X-Y) = chainQ X - chainQ Y := by
  ext i j
  by_cases he : i = j
  · subst j
    simp only [chainQ,p_sub,diagonal_apply_eq,diag_apply,Matrix.sub_apply]
    ring
  · simp [chainQ,p_sub,he]; ring

theorem j_sub (D X Y : Mat d) : chainJ D (X-Y) = chainJ D X - chainJ D Y := by
  ext i j
  simp only [chainJ,Matrix.of_apply,Matrix.sub_apply,sub_div]

theorem t_sub (D T X Y : Mat d) : rootT D T (X-Y) = rootT D T X - rootT D T Y := by
  ext i j
  simp only [rootT,p_sub,Matrix.of_apply,Matrix.sub_apply]
  ring

theorem r_sub (b : ℝ) (D R X Y : Mat d) : rootR b D R (X-Y) = rootR b D R X - rootR b D R Y := by
  ext i j
  simp only [rootR,q_sub,Matrix.of_apply,Matrix.sub_apply]
  ring

theorem Param.hessian_sub (z : Param) (X Y : Mat (2*n+1)) :
    z.Hess n (X-Y) = z.polar n X X + z.polar n Y Y - 2 * z.polar n X Y := by
  simp only [Param.Hess,chainHessian,polar,raw,K,p_sub,q_sub,j_sub,t_sub,r_sub,
    Response.bracket,sub_mul,mul_sub,add_mul,mul_add,mul_neg,
    trace_add,trace_sub,trace_neg]
  ring

theorem Param.contrast_form (z : Param) (n : ℕ) (v : Family (2*n+1)) (i j : Fin (2*n+1)) :
    contrast (z.form n v) i j =
      z.Hess n (vecMulVec (v i) (v i) - vecMulVec (v j) (v j)) :=
  (z.hessian_sub _ _).symm


private theorem p_cont : Continuous (chainP (d := d)) := by
  apply continuous_matrix
  intro i j
  simp only [chainP,diagonal_apply]
  split_ifs <;> fun_prop

private theorem q_cont : Continuous (chainQ (d := d)) := by
  apply continuous_matrix
  intro i j
  simp only [chainQ,chainP,diagonal_apply,diag_apply,Matrix.sub_apply]
  split_ifs <;> fun_prop

private theorem j_cont (D : Mat d) : Continuous (chainJ D) := by
  apply continuous_matrix
  intro i j
  simp only [chainJ,Matrix.of_apply,div_eq_mul_inv]
  fun_prop

private theorem t_cont (D T : Mat d) : Continuous (rootT D T) := by
  have h := p_cont (d := d)
  apply continuous_matrix
  intro i j
  simp only [rootT,Matrix.of_apply,div_eq_mul_inv]
  fun_prop

private theorem r_cont (b : ℝ) (D R : Mat d) : Continuous (rootR b D R) := by
  have h := q_cont (d := d)
  apply continuous_matrix
  intro i j
  simp only [rootR,Matrix.of_apply,div_eq_mul_inv]
  fun_prop

private theorem Param.coefficients (z : Param) (i j : Fin 4) :
    Continuous (fun t => cPhys (z.line t).r₁ (z.line t).r₂ (z.line t).r₃ (z.line t).r₄
      (z.line t).α i j) := by
  have h (k : Fin 4) : Continuous (fun w =>
      ![(z.line w).r₁,(z.line w).r₂,(z.line w).r₃,(z.line w).r₄] k) := by
    fin_cases k <;> simp [line] <;> fun_prop
  have hp : Continuous fun t => (z.line t).r₁ + (z.line t).r₂ := by
    simp only [line]; fun_prop
  have ha : Continuous fun t => (z.line t).α := by simp only [line]; fun_prop
  exact ((h i).mul (h j)).mul (ha.add (((h i).sub hp).mul ((h j).sub hp)))


private theorem Param.raw_cont (z : Param) (n : ℕ) :
    Continuous fun w : ℝ × Mat (2*n+1) × Mat (2*n+1) => (z.line w.1).raw n w.2.1 w.2.2 := by
  have hC := z.coefficients
  have hl : Continuous fun t => (z.line t).lam := by
    simp only [lam,lamPhys,leftEdge,meanCross]; fun_prop
  have hn : Continuous fun t => (z.line t).nu := by
    simp only [nu,nuPhys,rightEdge,meanCross]; fun_prop
  have hp : Continuous fun t => (z.line t).p := by
    simp only [p,pPhys,leftCross]; fun_prop
  have hq : Continuous fun t => (z.line t).q := by
    simp only [q,qPhys,rightCross]; fun_prop
  have hh : Continuous fun t => (z.line t).h := by
    simp only [h,hPhys,mixedCross]; fun_prop
  have hK : Continuous fun t => (z.line t).K n := by
    apply continuous_matrix
    intro i j
    exact continuous_iff_continuousAt.mpr fun t => (z.analytic_line n t i j).continuousAt
  have hP := p_cont (d := 2*n+1)
  have hQ := q_cont (d := 2*n+1)
  have hJ := j_cont (DPhys n)
  have hT := t_cont (DPhys n) (TPhys n)
  have hR := r_cont (bPhys n) (DPhys n) (RPhys n)
  have hl' : Continuous fun w : ℝ × Mat (2*n+1) × Mat (2*n+1) => (z.line w.1).lam := hl.comp continuous_fst
  have hn' : Continuous fun w : ℝ × Mat (2*n+1) × Mat (2*n+1) => (z.line w.1).nu := hn.comp continuous_fst
  have hp' : Continuous fun w : ℝ × Mat (2*n+1) × Mat (2*n+1) => (z.line w.1).p := hp.comp continuous_fst
  have hq' : Continuous fun w : ℝ × Mat (2*n+1) × Mat (2*n+1) => (z.line w.1).q := hq.comp continuous_fst
  have hh' : Continuous fun w : ℝ × Mat (2*n+1) × Mat (2*n+1) => (z.line w.1).h := hh.comp continuous_fst
  have hK' : Continuous fun w : ℝ × Mat (2*n+1) × Mat (2*n+1) => (z.line w.1).K n := hK.comp continuous_fst
  simp only [raw,bracket]
  fun_prop

theorem Param.form_cont (z : Param) (n : ℕ) :
    Continuous fun w : ℝ × Family (2*n+1) => (z.line w.1).form n w.2 := by
  have hm (i : Fin (2*n+1)) : Continuous fun w : ℝ × Family (2*n+1) =>
      vecMulVec (w.2 i) (w.2 i) := by
    apply continuous_matrix
    intro i j
    simp only [vecMulVec_apply]
    fun_prop
  have hr i j := (z.raw_cont n).comp (continuous_fst.prodMk ((hm i).prodMk (hm j)))
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((hr i j).add (hr j i)).div_const _

end SynchronousBinary.Tsirelson.Band

