import SynchronousBinary.Tsirelson.SmoothTraceDerivative
import SynchronousBinary.Tsirelson.CornerPhaseGrid
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The scalar antiderivative in (11.7), the exact splitting from (11.6),
and uniform first- and second-derivative estimates on the whole interval. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open Threshold Filter Topology
set_option maxHeartbeats 950000

def G (μ β x : ℝ) := (1 - rad μ β x) / (2*β)
def core (μ β x : ℝ) := (x-μ)*G μ β x - (G μ β x)^2/2 + β*(G μ β x)^3/3
def primitive (μ β x : ℝ) := core μ β x - core μ β 0

def perturbation (κ μ β c x : ℝ) := -κ * primitive μ β x + c*x
def gradient (κ μ β c x : ℝ) := -κ * G μ β x + c

theorem invCurve_eq (U μ β x : ℝ) : invCurve U μ β x = U + G μ β x := rfl

theorem integral_decomposition (U μ β x : ℝ) :
    (∫ u in (0:ℝ)..(invCurve U μ β x), (x - curve U μ β u)) =
      U*(x-μ) + U^2/2 + β*U^3/3 + primitive μ β x + core μ β 0 := by
  let F (u : ℝ) := (x-μ)*(u-U) - (u-U)^2/2 + β*(u-U)^3/3
  have hd (u : ℝ) : HasDerivAt F (x - curve U μ β u) u := by
    have hp := (hasDerivAt_id' u).sub_const U
    convert (((hp.const_mul (x-μ)).sub ((hp.pow 2).div_const 2)).add
      (((hp.pow 3).const_mul β).div_const 3)) using 1
    all_goals first | rfl | (simp only [curve]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u => x - curve U μ β u) by unfold curve;fun_prop).intervalIntegrable _ _)]
  rw [invCurve_eq]
  unfold F primitive core
  ring

variable {μ β x κ c : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
include hm hb

theorem positive_disc (hx : x ∈ Interval) : 0 < 1-4*β*(x-μ) := by
  obtain ⟨⟨h,_⟩,he⟩ := Response.rad_bounds hm hb hx
  nlinarith

theorem G_equation (hx : x ∈ Interval) : x - μ - G μ β x + β * G μ β x ^ 2 = 0 := by
  have he := (curve_inverse (U := 2) le_rfl hm.1 hm.2 hb.1 hb.2 hx.1 hx.2).1
  rw [curve,invCurve_eq] at he
  linarith only [he]

theorem G_bound (hx : x ∈ Interval) : |G μ β x| ≤ 6 := by
  have he := (curve_inverse (U := 2) le_rfl hm.1 hm.2 hb.1 hb.2 hx.1 hx.2).2.2
  rw [invCurve_eq,Set.mem_Icc] at he
  rw [abs_le]
  constructor <;> linarith

theorem G_derivative (hx : x ∈ Interval) : HasDerivAt (G μ β) (1/rad μ β x) x := by
  have hd := (((hasDerivAt_id' x).sub_const μ).const_mul (4*β)).const_sub 1
  have hr := hd.sqrt (positive_disc hm hb hx).ne'
  convert (hr.const_sub 1).div_const (2*β) using 1
  all_goals first | rfl | (unfold rad;field_simp [hb.1.ne'];ring)

theorem G_second_bound (hx : x ∈ Interval) : |1/rad μ β x| ≤ 2 := by
  have h := (Response.rad_bounds hm hb hx).1.1
  have h' : 0 < rad μ β x := by linarith
  rw [abs_of_pos (by positivity),div_le_iff₀ h']
  linarith

theorem primitive_derivative (hx : x ∈ Interval) : HasDerivAt (primitive μ β) (G μ β x) x := by
  have hd := G_derivative hm hb hx
  convert (((((hasDerivAt_id' x).sub_const μ).mul hd).sub ((hd.pow 2).div_const 2)).add
      (((hd.pow 3).const_mul β).div_const 3)).sub_const (core μ β 0) using 1
  all_goals first | rfl | linear_combination -(1/rad μ β x) * G_equation hm hb hx

theorem primitive_integral (hx : x ∈ Interval) :
    (∫ t in (0:ℝ)..x, G μ β t) = primitive μ β x := by
  have hsub := Set.uIcc_subset_Icc (show (0:ℝ) ∈ Interval by norm_num [Interval]) hx
  have hc : ContinuousOn (G μ β) Interval :=
    fun _ ht => (G_derivative hm hb ht).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => primitive_derivative hm hb (hsub ht)) ((hc.mono hsub).intervalIntegrable)]
  simp [primitive]

theorem gradient_bound_scalar (κ c : ℝ) (hx : x ∈ Interval) :
    |gradient κ μ β c x| ≤ 6 * |κ| + |c| := by
  unfold gradient
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,mul_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (G_bound hm hb hx) (abs_nonneg _)) le_rfl

theorem perturbation_derivative (κ c : ℝ) (hx : x ∈ Interval) :
    HasDerivAt (perturbation κ μ β c) (gradient κ μ β c x) x := by
  simpa only [perturbation,gradient,mul_one] using!
    ((primitive_derivative hm hb hx).const_mul (-κ)).add ((hasDerivAt_id' x).const_mul c)

theorem gradient_derivative (κ c : ℝ) (hx : x ∈ Interval) :
    HasDerivAt (gradient κ μ β c) (-κ*(1/rad μ β x)) x :=
  ((G_derivative hm hb hx).const_mul (-κ)).add_const c

theorem gradient_scalar (κ c : ℝ) :
    ∀ s ∈ Interval, ∀ t ∈ Interval,
      |perturbation κ μ β c t - perturbation κ μ β c s - gradient κ μ β c s * (t-s)| ≤
        (2*|κ|) * (t-s)^2 := by
  apply scalar_remainder (by positivity) (fun _ ht => perturbation_derivative hm hb κ c ht)
  apply derivative_lipschitz (fun _ ht => gradient_derivative hm hb κ c ht)
  intro t ht
  rw [abs_mul,abs_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right (G_second_bound hm hb ht) (abs_nonneg _)

open scoped ComplexOrder

theorem perturbation_remainder {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ) (ht : ∀ x y, τ (x*y) = τ (y*x)) {X Y : B}
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hx' : spectrum ℝ X ⊆ Interval) (hy' : spectrum ℝ Y ⊆ Interval) (κ c : ℝ) :
    |(τ (cfc (perturbation κ μ β c) X - cfc (perturbation κ μ β c) Y -
      cfc (gradient κ μ β c) Y * (X-Y))).re| ≤ (2*|κ|) * ‖τ.toPreGNS (X-Y)‖^2 :=
  remainder τ ht hx hy hx' hy'
    (fun _ h => (perturbation_derivative hm hb κ c h).continuousAt.continuousWithinAt)
    (fun _ h => (gradient_derivative hm hb κ c h).continuousAt.continuousWithinAt)
    (gradient_scalar hm hb κ c)

theorem perturbation_gradient {B : Type*} [CStarAlgebra B] {Y : B}
    (hy : IsSelfAdjoint Y) (hy' : spectrum ℝ Y ⊆ Interval) (κ c : ℝ) :
    ‖cfc (gradient κ μ β c) Y‖ ≤ 6*|κ|+|c| :=
  gradient_bound hy hy'
    (fun _ h => (gradient_derivative hm hb κ c h).continuousAt.continuousWithinAt)
    (fun _ h => gradient_bound_scalar hm hb κ c h)

end SynchronousBinary.Tsirelson.SmoothTrace
