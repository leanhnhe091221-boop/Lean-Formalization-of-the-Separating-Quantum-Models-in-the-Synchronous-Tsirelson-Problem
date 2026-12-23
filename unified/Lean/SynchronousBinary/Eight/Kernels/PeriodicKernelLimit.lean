import SynchronousBinary.Eight.Kernels.PeriodicKernelError
import SynchronousBinary.Eight.Kernels.DyadicKernel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Dist

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open Filter
open scoped Topology

theorem level_tendsto_right (a : ℕ) :
    Tendsto (fun N : ℕ => level (N+a)) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    simpa [level, pow_add, mul_assoc] using (ht.mul_const ((1/2:ℝ)^a)).const_mul u
  · exact Eventually.of_forall fun N => by
      change 0<level (N+a)
      unfold level u
      positivity

theorem level_ratio (N a b : ℕ) (hab : a≤b) :
    level (N+b)=(1/2:ℝ)^(b-a)*level (N+a) := by
  unfold level
  rw [show N+b=(N+a)+(b-a) by omega, pow_add]
  ring

theorem atom_pairing_limit_ordered (a b : ℕ) (hab : a≤b) :
    Tendsto (fun N : ℕ => Real.sqrt (level (N+a)*level (N+b))*
      weightKernel 256 (level (N+a)) (level (N+b)))
      atTop (𝓝 (dyadicKernelLimit (b-a))) := by
  have h := (dyadic_kernel_atom_limit (b-a)).comp (level_tendsto_right a)
  simpa only [Function.comp_def, level_ratio _ a b hab] using h

theorem atom_pairing_limit (a b : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt (level (N+a)*level (N+b))*
      weightKernel 256 (level (N+a)) (level (N+b)))
      atTop (𝓝 (dyadicKernelLimit (Nat.dist a b))) := by
  rcases le_total a b with hab | hba
  · simpa only [Nat.dist_eq_sub_of_le hab] using atom_pairing_limit_ordered a b hab
  · have h := atom_pairing_limit_ordered b a hba
    rw [Nat.dist_eq_sub_of_le_right hba]
    apply h.congr
    intro N
    rw [mul_comm (level (N+b)) (level (N+a)), weightKernel_symmetric]

theorem level_scale (N a b : ℕ) :
    Real.sqrt (level (N+a)*level (N+b))=
      u*(1/2:ℝ)^N*Real.sqrt ((1/2:ℝ)^a*(1/2:ℝ)^b) := by
  unfold level
  rw [pow_add, pow_add]
  rw [show u*((1/2:ℝ)^N*(1/2:ℝ)^a)*(u*((1/2:ℝ)^N*(1/2:ℝ)^b))=
    (u*(1/2:ℝ)^N)*(u*(1/2:ℝ)^N)*((1/2:ℝ)^a*(1/2:ℝ)^b) by ring,
    Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self (by unfold u; positivity)]

theorem scaled_polynomial_error_tendsto (a b : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt (level (N+a)*level (N+b))*
      (6*((N+a:ℕ):ℝ)*((N+b:ℕ):ℝ))) atTop (𝓝 0) := by
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have h := ((h₂.add (h₁.const_mul ((a:ℝ)+(b:ℝ)))).add
    (h₀.const_mul ((a:ℝ)*(b:ℝ)))).const_mul
    (6*u*Real.sqrt ((1/2:ℝ)^a*(1/2:ℝ)^b))
  simp only [mul_zero, add_zero] at h
  apply h.congr
  intro N
  rw [level_scale, Nat.cast_add, Nat.cast_add]
  ring

theorem scaled_pairing_error_tendsto (a b : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt (level (N+a)*level (N+b))*
      (pairing (N+a) (N+b)-weightKernel 256 (level (N+a)) (level (N+b))))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (scaled_polynomial_error_tendsto a b)
  filter_upwards [eventually_ge_atTop 4] with N hN
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pairing_error (N+a) (N+b) (by omega) (by omega))
    (Real.sqrt_nonneg _)

/-- The complete successive-period pairing limit, for the explicit signed orbit measures. -/
theorem period_pairings (a b : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt (level (N+a)*level (N+b))*pairing (N+a) (N+b))
      atTop (𝓝 (dyadicKernelLimit (Nat.dist a b))) := by
  have h := (scaled_pairing_error_tendsto a b).add (atom_pairing_limit a b)
  simp only [zero_add] at h
  apply h.congr
  intro N
  ring

end SynchronousBinary.PeriodicKernel
