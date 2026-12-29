import SynchronousBinary.Tsirelson.BandParameters
import SynchronousBinary.Tsirelson.BandSpectral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Vandermonde

/-! The trace-power discriminant equals the squared Vandermonde determinant.
This supplies the generic simple-spectrum perturbation after Lemma 14.1. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Matrix Filter Topology
variable {d : ℕ}

def disc (K : Mat d) := (Matrix.of fun i j : Fin d => trace (K^(i.val+j.val))).det

theorem transposed_eigenbasis {K : Mat d} {v : Family d} {e : Fin d → ℝ}
    (h : ∀ i, Eig K (e i) (v i)) :
    K * (Matrix.of v)ᵀ = (Matrix.of v)ᵀ * diagonal e := by
  ext i j
  rw [mul_diagonal]; simpa only [mul_apply,transpose_apply,of_apply,mul_comm (v j i)] using h j i

theorem spectral_trace {K : Mat d} {v : Family d} {e : Fin d → ℝ}
    (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i)) (n : ℕ) :
    trace (K^n) = ∑ i, (e i)^n := by
  let U := Matrix.of v
  have hu : U * Uᵀ = 1 := by
    ext i j
    simpa only [U, mul_apply, transpose_apply, of_apply, one_apply] using ho i j
  have h : K^n * Uᵀ = Uᵀ * (diagonal e)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,transposed_eigenbasis he,← Matrix.mul_assoc,
        ih,Matrix.mul_assoc]
  calc
    trace (K^n) = trace (K^n * (Uᵀ * U)) := by rw [mul_eq_one_comm.mp hu,Matrix.mul_one]
    _ = trace (U * (Uᵀ * diagonal e ^ n)) := by
      rw [← Matrix.mul_assoc,h,trace_mul_comm]
    _ = ∑ i, (e i)^n := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul,diagonal_pow,trace_diagonal]; rfl


theorem disc_ne_zero {K : Mat d} {v : Family d} {e : Fin d → ℝ}
    (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i)) :
    disc K ≠ 0 ↔ Function.Injective e := by
  have h : (Matrix.of fun i j : Fin d => trace (K^(i.val+j.val))) =
      (vandermonde e)ᵀ * vandermonde e := by
    ext i j
    rw [of_apply,spectral_trace ho he]; simp only [pow_add,mul_apply,transpose_apply,vandermonde_apply]
  rw [disc,h,det_mul,det_transpose,mul_ne_zero_iff,and_self,det_vandermonde_ne_zero_iff]

theorem disc_diagonal {e : Fin d → ℝ} (hi : Function.Injective e) :
    disc (diagonal e) ≠ 0 := by
  have h : (Matrix.of fun i j : Fin d => trace ((diagonal e)^(i.val+j.val))) =
      (vandermonde e)ᵀ * vandermonde e := by
    ext i j
    rw [of_apply,diagonal_pow,trace_diagonal]; simp only [Pi.pow_apply,pow_add,mul_apply,
      transpose_apply,vandermonde_apply]
  rw [disc,h,det_mul,det_transpose,mul_ne_zero_iff,and_self,det_vandermonde_ne_zero_iff]
  exact hi

private lemma analSum {ι : Type*} [Fintype ι] {t : ℝ} (f : ι → ℝ → ℝ)
    (h : ∀ i, AnalyticAt ℝ (f i) t) : AnalyticAt ℝ (fun y => ∑ i, f i y) t := by
  simpa only [← Finset.sum_apply] using Finset.analyticAt_sum Finset.univ (fun i _ => h i)

private lemma analProd {ι : Type*} [Fintype ι] {t : ℝ} (f : ι → ℝ → ℝ)
    (h : ∀ i, AnalyticAt ℝ (f i) t) : AnalyticAt ℝ (fun y => ∏ i, f i y) t := by
  simpa only [← Finset.prod_apply] using Finset.analyticAt_prod Finset.univ (fun i _ => h i)


theorem analytic_discriminant {K : ℝ → Mat d} {t : ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun w => K w i j) t) :
    AnalyticAt ℝ (fun w => disc (K w)) t := by
  have hp (n : ℕ) (i j) : AnalyticAt ℝ (fun w => (K w ^ n) i j) t := by
    induction n generalizing i j with
    | zero => simp only [pow_zero]; exact analyticAt_const
    | succ n ih =>
      simp only [pow_succ,mul_apply]
      exact analSum (fun r w => (K w ^ n) i r * K w r j) fun r => (ih i r).mul (h r j)
  have ht (n : ℕ) : AnalyticAt ℝ (fun w => trace (K w ^ n)) t :=
    analSum (fun i w => (K w ^ n) i i) fun i => hp n i i
  simp only [disc,det_apply',Matrix.of_apply]
  refine analSum _ (fun σ => AnalyticAt.mul analyticAt_const ?_)
  exact analProd (fun i w => trace (K w ^ ((σ i).val + i.val))) fun _ => ht _

theorem generic_discriminant {K : ℝ → Mat d}
    (h : ∀ t i j, AnalyticAt ℝ (fun w => K w i j) t)
    (hd : disc (K 1) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), disc (K t) ≠ 0 := by
  have ha : AnalyticOnNhd ℝ (fun t => disc (K t)) Set.univ :=
    fun t _ => analytic_discriminant (h t)
  rcases (ha 0 trivial).eventually_eq_zero_or_eventually_ne_zero with hz|hn
  · have he : (fun t => disc (K t)) = fun _ => (0:ℝ) :=
      ha.eq_of_eventuallyEq analyticOnNhd_const hz
    exact (hd (congrFun he 1)).elim
  · exact hn


theorem xPhys_half {n : ℕ} (i : Rigid.Site n) : ∃ k : ℤ, xPhys i = bPhys n * (k + 1/2 : ℝ) := by
  have hb : 2 = bPhys n * ((n:ℝ) + 1/2) := by
    unfold bPhys Rigid.size
    push_cast
    field_simp
    ring
  unfold xPhys Rigid.coord
  split
  · refine ⟨(n:ℤ) - i.val,?_⟩
    push_cast
    linarith
  · refine ⟨(i.val:ℤ) - n,?_⟩
    push_cast
    linarith

def benchmark : Param := ⟨1,1,2,2,3/5⟩
def benchDiag {n : ℕ} (i : Rigid.Site n) :=
  (2/5)*xPhys i - ((2/5 + 6/5)/(2*bPhys n))*(xPhys i*xPhys i)

theorem benchmark_matrix (n : ℕ) :
    benchmark.K n = diagonal benchDiag := by
  have h : benchmark.lam = 2/5 ∧ benchmark.nu = 6/5 ∧ benchmark.p = 0 ∧
      benchmark.q = 0 ∧ benchmark.h = 0 := by
    simp [benchmark,Param.lam,Param.nu,Param.p,Param.q,Param.h,lamPhys,nuPhys,pPhys,
      qPhys,hPhys,leftEdge,rightEdge,mixedCross,meanCross,leftCross,rightCross,cPhys,
      Threshold.interaction] <;> norm_num
  simp only [Param.K,Response.multiplier,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    zero_div,zero_smul,sub_zero,add_zero]
  ext i j
  by_cases e : i = j
  · subst j
    simp [DPhys,benchDiag]
  · simp [DPhys,e]


theorem benchmark_simple (n : ℕ) : disc (benchmark.K n) ≠ 0 := by
  rw [benchmark_matrix]
  apply disc_diagonal
  intro i j he
  by_contra hij
  have hdiff := sub_ne_zero.mpr ((xPhys_injective n).ne hij)
  have hb := bPhys_pos n
  unfold benchDiag at he
  field_simp at he
  have hsum : bPhys n - 2*(xPhys i+xPhys j) = 0 := by
    apply (mul_eq_zero.mp (show (xPhys i-xPhys j)*(bPhys n-2*(xPhys i+xPhys j))=0 by
      linarith)).resolve_left hdiff
  obtain ⟨u,hu⟩ := xPhys_half i
  obtain ⟨v,hv⟩ := xPhys_half j
  rw [hu,hv] at hsum
  have h : 2*(u:ℝ)+2*(v:ℝ)+1 = 0 := by
    apply (mul_eq_zero.mp (show bPhys n*(2*(u:ℝ)+2*(v:ℝ)+1)=0 by linarith)).resolve_left hb.ne'
  have h' : 2*u+2*v+1=0 := by exact_mod_cast h
  omega

def Param.line (z : Param) (t : ℝ) : Param :=
  ⟨(1-t)*z.r₁+t,(1-t)*z.r₂+t,(1-t)*z.r₃+2*t,(1-t)*z.r₄+2*t,(1-t)*z.α+3*t/5⟩

@[simp] theorem Param.line_zero (z : Param) : z.line 0 = z := by simp [line]
@[simp] theorem Param.line_one (z : Param) : z.line 1 = benchmark := by simp [line,benchmark]


theorem Param.symmetric (z : Param) (n : ℕ) : (z.K n).IsSymm := by
  unfold K Response.multiplier Matrix.IsSymm
  simp only [transpose_sub,transpose_add,transpose_smul,transpose_mul,TPhys_symm,RPhys_symm,
    DPhys,diagonal_transpose]
  rw [add_comm (RPhys n * TPhys n)]

theorem Param.analytic_line (z : Param) (n : ℕ) (t : ℝ) (i j : Rigid.Site n) :
    AnalyticAt ℝ (fun w => (z.line w).K n i j) t := by
  let C (w : ℝ) := cPhys (z.line w).r₁ (z.line w).r₂ (z.line w).r₃ (z.line w).r₄ (z.line w).α
  have hC (a b : Fin 4) : AnalyticAt ℝ (fun w => C w a b) t := by
    have hr (k : Fin 4) : AnalyticAt ℝ (fun w =>
        ![(z.line w).r₁,(z.line w).r₂,(z.line w).r₃,(z.line w).r₄] k) t := by
      fin_cases k <;> simp [line] <;> fun_prop
    let p w := (z.line w).r₁ + (z.line w).r₂
    have hp : AnalyticAt ℝ p t := by unfold p line; dsimp; fun_prop
    have ha : AnalyticAt ℝ (fun w => (z.line w).α) t := by simp only [line]; fun_prop
    exact ((hr a).mul (hr b)).mul (ha.add (((hr a).sub hp).mul ((hr b).sub hp)))


  have hm : AnalyticAt ℝ (fun w => meanCross (C w)) t := by
    unfold meanCross
    simp only [div_eq_mul_inv]
    fun_prop
  have hl : AnalyticAt ℝ (fun w => (z.line w).lam) t := (hC 0 1).sub hm
  have hn : AnalyticAt ℝ (fun w => (z.line w).nu) t := (hC 2 3).sub hm
  have hp : AnalyticAt ℝ (fun w => (z.line w).p) t := by
    change AnalyticAt ℝ (fun w => leftCross (C w)) t
    simp only [leftCross,div_eq_mul_inv]; fun_prop
  have hq : AnalyticAt ℝ (fun w => (z.line w).q) t := by
    change AnalyticAt ℝ (fun w => rightCross (C w)) t
    simp only [rightCross,div_eq_mul_inv]; fun_prop
  have hh : AnalyticAt ℝ (fun w => (z.line w).h) t := by
    change AnalyticAt ℝ (fun w => mixedCross (C w)) t
    simp only [mixedCross,div_eq_mul_inv]; fun_prop
  simp only [K,Response.multiplier,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,div_eq_mul_inv]
  fun_prop

theorem Param.generic_line (z : Param) (n : ℕ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), disc ((z.line t).K n) ≠ 0 :=
  generic_discriminant (K := fun t => (z.line t).K n) (z.analytic_line n)
    (by rw [line_one]; exact benchmark_simple _)

end SynchronousBinary.Tsirelson.Band

