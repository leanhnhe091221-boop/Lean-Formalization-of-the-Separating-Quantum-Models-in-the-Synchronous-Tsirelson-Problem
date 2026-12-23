import SynchronousBinary.Eight.Kernels.Weights
import Mathlib.Tactic

noncomputable section
namespace SynchronousBinary

theorem rho_bounds (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ rho x ∧ rho x ≤ 1 := by
  unfold rho
  constructor
  · positivity
  · apply (div_le_one (by positivity : 0 < 1+x)).2
    linarith

theorem rho_difference_bound (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    |rho x-rho z| ≤ 2*|x-z| := by
  have he : rho x-rho z = 2*(z-x)/((1+x)*(1+z)) := by
    unfold rho
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_pos (by positivity : 0<(1+x)*(1+z)), abs_sub_comm z x]
  apply (div_le_iff₀ (by positivity : 0<(1+x)*(1+z))).2
  have hd : 1 ≤ (1+x)*(1+z) := by nlinarith [mul_nonneg hx hz]
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*|x-z| by positivity)]

theorem reciprocal_affine_difference_bound (c b x z : ℝ)
    (hc : 1 ≤ c) (hb : 0 ≤ b) (hx : 0 < x) (hz : 0 < z) :
    |1/(c*x+b)-1/(c*z+b)| ≤ |x-z|/(x*z) := by
  have hc0 : 0 < c := by linarith
  have he : 1/(c*x+b)-1/(c*z+b) = c*(z-x)/((c*x+b)*(c*z+b)) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_pos hc0,
    abs_of_pos (by positivity : 0<(c*x+b)*(c*z+b)), abs_sub_comm z x]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hd : c*(x*z) ≤ (c*x+b)*(c*z+b) := by
    have h₁ : c*(x*z) ≤ (c*x)*(c*z) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ c*x*z by positivity)]
    nlinarith [mul_nonneg (show 0≤c*x by positivity) hb,
      mul_nonneg (show 0≤c*z by positivity) hb, sq_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (x-z))]

/-- Uniform reciprocal-coordinate control of the actual rational kernel. -/
theorem weightKernel_reciprocal_bound (x z y : ℝ)
    (hx : 0<x) (_hx1 : x≤1) (hz : 0<z) (hz1 : z≤1)
    (hy : 0<y) (hy1 : y≤1) :
    |weightKernel 256 x y-weightKernel 256 z y| ≤ 2*|1/x-1/z| := by
  let D := |x-z|/(x*z)
  have hD : 0≤D := by positivity
  have hρy := rho_bounds y hy.le hy1
  have hρz := rho_bounds z hz.le hz1
  have hfirst : |rho y/(256*x+y)-rho y/(256*z+y)| ≤ D := by
    rw [show rho y/(256*x+y)-rho y/(256*z+y)=
      rho y*(1/(256*x+y)-1/(256*z+y)) by ring, abs_mul, abs_of_nonneg hρy.1]
    exact (mul_le_mul_of_nonneg_left
      (reciprocal_affine_difference_bound 256 y x z (by norm_num) hy.le hx hz) hρy.1).trans
      (by nlinarith)
  have hrho : |(rho x-rho z)/(256*y+x)| ≤ 2*D := by
    rw [abs_div, abs_of_pos (by positivity : 0<256*y+x)]
    apply (div_le_iff₀ (by positivity : 0<256*y+x)).2
    have hden : x*z ≤ 256*y+x := by nlinarith [mul_pos hy hx]
    have hq : |x-z| ≤ D*(256*y+x) := by
      have hbase : |x-z|=D*(x*z) := by dsimp [D]; field_simp
      rw [hbase]
      exact mul_le_mul_of_nonneg_left hden hD
    linarith [rho_difference_bound x z hx.le hz.le]
  have hrecip : |rho z*(1/(256*y+x)-1/(256*y+z))| ≤ D := by
    rw [abs_mul, abs_of_nonneg hρz.1]
    have hb := reciprocal_affine_difference_bound 1 (256*y) x z
      (by norm_num) (by positivity) hx hz
    simp only [one_mul] at hb
    rw [add_comm x (256*y), add_comm z (256*y)] at hb
    exact (mul_le_mul_of_nonneg_left hb hρz.1).trans (by nlinarith)
  have hsecond : |rho x/(256*y+x)-rho z/(256*y+z)| ≤ 3*D := by
    rw [show rho x/(256*y+x)-rho z/(256*y+z)=
      (rho x-rho z)/(256*y+x)+rho z*(1/(256*y+x)-1/(256*y+z)) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have htotal : |weightKernel 256 x y-weightKernel 256 z y| ≤ 2*D := by
    unfold weightKernel
    rw [show (rho y/(256*x+y)+rho x/(256*y+x))/2-
      (rho y/(256*z+y)+rho z/(256*y+z))/2=
      ((rho y/(256*x+y)-rho y/(256*z+y))+
        (rho x/(256*y+x)-rho z/(256*y+z)))/2 by ring,
      abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    exact (abs_add_le _ _).trans (by linarith)
  have he : |1/x-1/z|=D := by
    rw [show 1/x-1/z=(z-x)/(x*z) by field_simp,
      abs_div, abs_of_pos (mul_pos hx hz), abs_sub_comm z x]
  rwa [he]

end SynchronousBinary
