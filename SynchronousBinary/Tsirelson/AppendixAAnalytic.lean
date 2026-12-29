import SynchronousBinary.Tsirelson.ResponseAnalytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Analytic root labels for a real matrix family with simple real spectrum
at its base point. Labeling is local, with the prescribed initial values. -/
noncomputable section
set_option maxHeartbeats 800000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter Topology Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {x : E} {A : E → Matrix ι ι ℝ} {r : ι → ℝ}

def residual (A : E → Matrix ι ι ℝ) (x : E) (a : ℝ) (z : E × ℝ) : ℝ :=
  (A (x + z.1)).charpoly.eval (a + z.2)

omit [CompleteSpace E] in
theorem residual_analytic (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) (a : ℝ) :
    AnalyticAt ℝ (residual A x a) 0 := by
  unfold residual
  simp only [Matrix.eval_charpoly,Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
  apply AnalyticAt.sub
  · split
    · exact analyticAt_const.add analyticAt_snd
    · exact analyticAt_const
  · have h := ha (σ i) i
    exact AnalyticAt.comp (f := fun z : E × ℝ => x + z.1) (g := fun y => A y (σ i) i)
      (by simpa using h) (analyticAt_const.add analyticAt_fst)

def rootFactor (r : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, (r i + t - r j)

theorem rootFactor_ne (h : Function.Injective r) (i : ι) : rootFactor r i 0 ≠ 0 := by
  simp only [rootFactor,add_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
    (fun e => (Finset.mem_erase.mp hj).1 (h e).symm)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem at_base (hp : (A x).charpoly = ∏ i, (X - C (r i))) (i : ι) (t : ℝ) :
    residual A x (r i) (0,t) = t * rootFactor r i t := by
  simp only [residual,add_zero,hp,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,rootFactor]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  ring

omit [CompleteSpace E] in
theorem residual_vertical (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hp : (A x).charpoly = ∏ i, (X - C (r i))) (i : ι) (v : ℝ) :
    fderiv ℝ (residual A x (r i)) 0 (0,v) = rootFactor r i 0 * v := by
  have hF := (residual_analytic ha (r i)).differentiableAt.hasFDerivAt
  have hv : HasDerivAt (fun t : ℝ => t * v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const v
  have hpath : HasDerivAt (fun t : ℝ => ((0:E), t * v)) (0,v) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk hv
  have he := hF.comp_hasDerivAt_of_eq 0 hpath (by simp; rfl)
  have hg : AnalyticAt ℝ (fun t : ℝ => rootFactor r i (t*v)) 0 := by
    unfold rootFactor
    apply Finset.analyticAt_fun_prod
    exact fun j _ => (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).sub analyticAt_const
  have h := he.deriv.symm
  simp only [Function.comp_def,at_base hp] at h
  rw [h,(hv.fun_mul hg.differentiableAt.hasDerivAt).deriv,zero_mul,zero_mul,add_zero,mul_comm]

theorem analytic_root (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hp : (A x).charpoly = ∏ i, (X - C (r i))) (hr : Function.Injective r) (i : ι) :
    ∃ f : E → ℝ, f x = r i ∧ AnalyticAt ℝ f x ∧
      ∀ᶠ y in 𝓝 x, (A y).charpoly.eval (f y) = 0 := by
  let U : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (.mk0 (rootFactor r i 0) (rootFactor_ne hr i))
  have hz : residual A x (r i) 0 = 0 := (at_base hp i 0).trans (zero_mul _)
  obtain ⟨g,hg,han,_,he,_⟩ := Response.implicit_zero _ U
    (residual_analytic ha (r i)) hz (fun v => (residual_vertical ha hp i v).trans (mul_comm _ _))
  have hy : AnalyticAt ℝ (fun y => y - x) x := analyticAt_id.sub analyticAt_const
  refine ⟨fun y => r i + g (y-x),by simp [hg],?_,?_⟩
  · exact analyticAt_const.add (AnalyticAt.comp (g := g) (by simpa using han) hy)
  · have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
      simpa using hy.continuousAt.tendsto
    filter_upwards [ht.eventually he] with y hy
    simpa only [residual,add_comm x,sub_add_cancel] using hy

theorem analytic_roots (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hp : (A x).charpoly = ∏ i, (X - C (r i))) (hr : Function.Injective r) :
    ∃ f : E → ι → ℝ, f x = r ∧ AnalyticAt ℝ f x ∧
      ∀ᶠ y in 𝓝 x, ∀ i, (A y).charpoly.eval (f y i) = 0 := by
  choose g hg hga he using analytic_root ha hp hr
  exact ⟨fun y i => g i y, funext hg, AnalyticAt.pi hga, Filter.eventually_all.mpr he⟩

end SynchronousBinary.Tsirelson.AppendixA
