import SynchronousBinary.Eight.Kernels.WeightKernelPerturbation
import Mathlib.Algebra.Order.Group.MinMax

/-! Clamping below the common positive support gives a bounded kernel on the
unit square, with a uniform Lipschitz constant in each coordinate. -/
noncomputable section
namespace SynchronousBinary

def clippedWeightKernel (c x y : ℝ) : ℝ := weightKernel 256 (max c x) (max c y)

theorem weightKernel_compact_bound (c x y : ℝ) (hc : 0<c)
    (hx : c≤x) (hx1 : x≤1) (hy : c≤y) (hy1 : y≤1) :
    |weightKernel 256 x y|≤1/c := by
  have hx0 := hc.trans_le hx
  have hy0 := hc.trans_le hy
  have hρx := rho_bounds x hx0.le hx1
  have hρy := rho_bounds y hy0.le hy1
  have hfirst : rho y/(256*x+y)≤1/c := by
    calc
      _ ≤ 1/(256*x+y) := div_le_div_of_nonneg_right hρy.2 (by positivity)
      _ ≤ 1/c := one_div_le_one_div_of_le hc (by linarith)
  have hsecond : rho x/(256*y+x)≤1/c := by
    calc
      _ ≤ 1/(256*y+x) := div_le_div_of_nonneg_right hρx.2 (by positivity)
      _ ≤ 1/c := one_div_le_one_div_of_le hc (by linarith)
  have hnonneg : 0≤weightKernel 256 x y := by
    have hρx0 := hρx.1
    have hρy0 := hρy.1
    unfold weightKernel
    positivity
  rw [abs_of_nonneg hnonneg]
  unfold weightKernel
  linarith

theorem weightKernel_compact_lipschitz (c x z y : ℝ) (hc : 0<c)
    (hx : c≤x) (hx1 : x≤1) (hz : c≤z) (hz1 : z≤1) (hy : c≤y) (hy1 : y≤1) :
    |weightKernel 256 x y-weightKernel 256 z y|≤(2/c^2)*|x-z| := by
  have hx0 := hc.trans_le hx
  have hz0 := hc.trans_le hz
  have he : |1/x-1/z|=|x-z|/(x*z) := by
    rw [show 1/x-1/z=(z-x)/(x*z) by field_simp,
      abs_div,abs_of_pos (mul_pos hx0 hz0),abs_sub_comm]
  have hprod : c*c≤x*z := mul_le_mul hx hz hc.le hx0.le
  calc
    _ ≤ 2*|1/x-1/z| := weightKernel_reciprocal_bound x z y hx0 hx1 hz0 hz1 (hc.trans_le hy) hy1
    _ = 2*(|x-z|/(x*z)) := by rw [he]
    _ ≤ 2*(|x-z|/(c*c)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hc) hprod) (by norm_num)
    _ = _ := by ring

theorem clippedWeightKernel_bound (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (x y : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1) :
    |clippedWeightKernel c x y|≤1/c :=
  weightKernel_compact_bound c _ _ hc (le_max_left _ _) (max_le hc1 hx.2)
    (le_max_left _ _) (max_le hc1 hy.2)

theorem clippedWeightKernel_lipschitz_left (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (x z y : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (hz : z∈Set.Icc (0:ℝ) 1)
    (hy : y∈Set.Icc (0:ℝ) 1) :
    |clippedWeightKernel c x y-clippedWeightKernel c z y|≤(2/c^2)*|x-z| := by
  have hm : |max c x-max c z|≤|x-z| := by
    simpa only [max_comm c] using abs_max_sub_max_le_abs x z c
  exact (weightKernel_compact_lipschitz c _ _ _ hc
    (le_max_left _ _) (max_le hc1 hx.2) (le_max_left _ _) (max_le hc1 hz.2)
    (le_max_left _ _) (max_le hc1 hy.2)).trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem clippedWeightKernel_lipschitz_right (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (x y z : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (hy : y∈Set.Icc (0:ℝ) 1)
    (hz : z∈Set.Icc (0:ℝ) 1) :
    |clippedWeightKernel c x y-clippedWeightKernel c x z|≤(2/c^2)*|y-z| := by
  have he (a b : ℝ) : clippedWeightKernel c a b=clippedWeightKernel c b a :=
    weightKernel_symmetric _ _ _
  rw [he x y,he x z]
  exact clippedWeightKernel_lipschitz_left c hc hc1 y z x hy hz hx

end SynchronousBinary
