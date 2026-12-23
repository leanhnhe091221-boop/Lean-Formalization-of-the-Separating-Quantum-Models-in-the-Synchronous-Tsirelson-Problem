import SynchronousBinary.Six.Analysis.SixImaginaryAxis
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The scalar imaginary-axis log potential. It is nonnegative and integrable
even at spectral value zero. No invertibility of the self-adjoint path is
required when it is subsequently integrated by spectral calculus. -/
noncomputable section
namespace SynchronousBinary.Six.Path.Potential
open Real Filter Set MeasureTheory
open scoped Real Topology

def scalar (x y : ℝ) := log (1+(x/y)^2)/2
lemma scalar_nonneg (x y : ℝ) : 0≤scalar x y := div_nonneg (Real.log_nonneg (by linarith only [sq_nonneg (x/y)])) (by norm_num)
lemma scalar_le {x R y : ℝ} (h : |x|≤R) : scalar x y≤scalar R y := by
  have v : 0≤R := (abs_nonneg x).trans h
  have sx : x^2≤R^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  dsimp [scalar]; rw [div_pow,div_pow]; gcongr

private def primitive (a t : ℝ) := t/2*log (t^2+a^2)-t*log t+a*arctan (t/a)
private lemma log_id {a t : ℝ} (t0 : 0<t) : log (1+(a/t)^2)=log (t^2+a^2)-2*log t := by
  rw [show 1+(a/t)^2=(t^2+a^2)/t^2 by field_simp,Real.log_div (by positivity) (by positivity),Real.log_pow]; norm_num
private lemma primitive_eq (a : ℝ) {t : ℝ} (t0 : 0<t) : primitive a t=t*scalar a t+a*arctan (t/a) := by dsimp [primitive,scalar]; rw [log_id t0]; ring
private lemma primitive_deriv {a : ℝ} (a0 : 0<a) (t : ℝ) (t0 : 0<t) : HasDerivAt (primitive a) (scalar a t) t := by
  have p : 0<t^2+a^2 := by positivity
  have l := (((hasDerivAt_id t).pow 2).add_const (a^2)).log p.ne'
  have main := (((hasDerivAt_id t).div_const 2).mul l).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_log t0.ne'))
  have arc := ((Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)).const_mul a
  have h := main.add arc
  convert! h using 1
  dsimp only [scalar]; rw [log_id t0]; dsimp only [id_eq,Function.comp_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Nat.cast_ofNat,pow_one,mul_one,add_zero]; field_simp; ring

private lemma primitive_limit {a : ℝ} (a0 : 0<a) : Tendsto (primitive a) atTop (𝓝 (a*(π/2))) := by
  have small : Tendsto (fun t : ℝ=>t*scalar a t) atTop (𝓝 0) := by
    apply squeeze_zero' (by filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht; exact mul_nonneg ht (scalar_nonneg _ _)) _ (tendsto_id.const_div_atTop (a^2/2))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have e := Real.log_le_sub_one_of_pos (by positivity : 0<1+(a/t)^2)
    calc t*scalar a t ≤ t*((a/t)^2/2) := by apply mul_le_mul_of_nonneg_left _ ht.le; dsimp [scalar]; linarith only [e]
         _ = _ := by change t*((a/t)^2/2)=a^2/2/t; field_simp
  have top : Tendsto (fun t : ℝ=>t/a) atTop atTop := by simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr a0)
  have arc := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp top
  have lim := small.add (arc.const_mul a); rw [zero_add] at lim; exact lim.congr' ((eventually_gt_atTop (0:ℝ)).mono (fun _ ht=>(primitive_eq a ht).symm))

theorem scalar_integral (x : ℝ) : IntegrableOn (scalar x) (Ioi 0) ∧ (∫ y in Ioi 0,scalar x y)=π/2*|x| := by
  by_cases z : x=0
  · subst x; have eq : scalar 0=fun _=>0 := by funext; simp [scalar]
    rw [eq]; simp
  let a := |x|; have a0 : 0<a := abs_pos.mpr z
  have ca : Continuous (primitive a) := by
    have c : Continuous (fun t : ℝ=>log (t^2+a^2)) := (continuous_id.pow 2 |>.add continuous_const).log (fun t=>ne_of_gt (by positivity : 0<t^2+a^2))
    exact (((continuous_id.div_const 2).mul c).sub Real.continuous_mul_log).add (Real.continuous_arctan.comp (continuous_id.div_const a) |>.const_mul a)
  have der := fun t (ht : t∈Ioi (0:ℝ))=>primitive_deriv a0 t ht
  have same : scalar x=scalar a := by funext y; dsimp [scalar,a]; rw [div_pow,div_pow,sq_abs]
  rw [same]; refine ⟨integrableOn_Ioi_deriv_of_nonneg ca.continuousAt.continuousWithinAt der (fun t _=>scalar_nonneg _ _) (primitive_limit a0),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg ca.continuousAt.continuousWithinAt der (fun t _=>scalar_nonneg _ _) (primitive_limit a0)]; simp [primitive,a,mul_comm]

end SynchronousBinary.Six.Path.Potential
