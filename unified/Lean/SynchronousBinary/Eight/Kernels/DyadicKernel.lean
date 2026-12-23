import SynchronousBinary.Eight.Kernels.DyadicKernelDefinitions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology
namespace SynchronousBinary

theorem scaled_weightKernel (t y : ℝ) (ht : 0 ≤ t) (hy : 0 < y) :
    Real.sqrt (y*(t*y))*weightKernel 256 y (t*y) =
      Real.sqrt t/2*(rho (t*y)/(256+t)+rho y/(1+256*t)) := by
  have hs : Real.sqrt (y*(t*y)) = y*Real.sqrt t := by
    rw [show y*(t*y)=(y*y)*t by ring, Real.sqrt_mul (mul_self_nonneg y),
      Real.sqrt_mul_self hy.le]
  rw [hs]
  unfold weightKernel
  have h₁ : 256+t ≠ 0 := by positivity
  have h₂ : 1+256*t ≠ 0 := by positivity
  rw [show 256*y+t*y=(256+t)*y by ring,
    show 256*(t*y)+y=(1+256*t)*y by ring]
  field_simp

theorem rho_tendsto_zero : Tendsto rho (𝓝 (0:ℝ)) (𝓝 1) := by
  have h : ContinuousAt rho 0 := by
    unfold rho
    exact (continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.add continuousAt_id) (by norm_num)
  simpa [rho] using h.tendsto

theorem dyadic_kernel_atom_limit (d : ℕ) :
    Tendsto (fun y : ℝ => Real.sqrt (y*((1/2:ℝ)^d*y))*
      weightKernel 256 y ((1/2:ℝ)^d*y)) (𝓝[>] 0) (𝓝 (dyadicKernelLimit d)) := by
  let t : ℝ := (1/2:ℝ)^d
  have ht : 0 ≤ t := by positivity
  have hty : Tendsto (fun y : ℝ => t*y) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul nhdsWithin_le_nhds :
      Tendsto (fun y : ℝ => t*y) (𝓝[>] 0) (𝓝 (t*0)))
  have hρt := rho_tendsto_zero.comp hty
  have hρ : Tendsto rho (𝓝[>] (0:ℝ)) (𝓝 1) :=
    rho_tendsto_zero.mono_left nhdsWithin_le_nhds
  have h := ((hρt.div_const (256+t)).add (hρ.div_const (1+256*t))).const_mul
    (Real.sqrt t/2)
  change Tendsto _ _ (𝓝 (Real.sqrt t/2*(1/(256+t)+1/(1+256*t))))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (scaled_weightKernel t y ht hy).symm

theorem dyadic_kernel_gap : dyadicKernelLimit 8 > dyadicKernelLimit 0 ∧
    dyadicKernelLimit 0 > 0 := by
  have hs : Real.sqrt (1/256:ℝ)=1/16 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  norm_num [dyadicKernelLimit, hs]

theorem dyadic_kernel_decay : Tendsto dyadicKernelLimit atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => (1/2:ℝ)^d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div (tendsto_const_nhds.add ht)
    (show (256:ℝ)+0 ≠ 0 by norm_num)
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).div (tendsto_const_nhds.add (ht.const_mul 256))
    (show (1:ℝ)+256*0 ≠ 0 by norm_num)
  change Tendsto (fun d : ℕ => Real.sqrt ((1/2:ℝ)^d)/2 *
    (1/(256+(1/2:ℝ)^d)+1/(1+256*(1/2:ℝ)^d))) atTop (𝓝 0)
  simpa only [Pi.div_apply, Real.sqrt_zero, zero_div, zero_mul] using
    (ht.sqrt.div_const 2).mul (h₁.add h₂)

/-- All conclusions of the paper's two-dyadic-level kernel lemma. -/
theorem dyadic_kernel :
    (∀ d : ℕ, Tendsto (fun y : ℝ => Real.sqrt (y*((1/2:ℝ)^d*y))*
      weightKernel 256 y ((1/2:ℝ)^d*y)) (𝓝[>] 0) (𝓝 (dyadicKernelLimit d))) ∧
    dyadicKernelLimit 8 > dyadicKernelLimit 0 ∧ dyadicKernelLimit 0 > 0 ∧
    Tendsto dyadicKernelLimit atTop (𝓝 0) :=
  ⟨dyadic_kernel_atom_limit, dyadic_kernel_gap.1, dyadic_kernel_gap.2, dyadic_kernel_decay⟩

end SynchronousBinary
