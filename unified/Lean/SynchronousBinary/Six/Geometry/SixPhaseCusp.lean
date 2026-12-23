import SynchronousBinary.Six.Clocks.SixClockSeries
import Mathlib.NumberTheory.ZetaValues

/-! The cusp in the equal-length determinant series. We sum the cosine series
*on the whole spectrum* before applying the trace. Its linear term is an
absolute value; replacing it with a Taylor series at phase zero would lose the
obstruction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.ClockIntegral
open Real Set Polynomial
open scoped ComplexOrder CStarAlgebra Topology

private theorem bernoulli2 (x : ℝ) :
    ((Polynomial.bernoulli 2).map (algebraMap ℚ ℝ)).eval x = x^2-x+(1/6:ℝ) := by
  norm_num [Polynomial.bernoulli,Finset.sum_range_succ,Polynomial.eval_add,Polynomial.map_monomial,
    Polynomial.eval_monomial,bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1),bernoulli'_two,
    _root_.bernoulli_one,Nat.choose]; ring

/-- Integrated phase difference with damping `e⁻²ᵗ`, first for a scalar. -/
theorem phase_cosine_series (s : ℝ) (hs : |s| ≤ 2*π) :
    HasSum (fun n : ℕ => (1-Real.cos ((n:ℝ)*s))/(n:ℝ)^2) (π*|s|/2 - s^2/4) := by
  let u := |s|/(2*π)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (abs_nonneg _) (by positivity), (div_le_one (by positivity)).mpr hs⟩
  have H := hasSum_one_div_nat_pow_mul_cos one_ne_zero hu
  norm_num only [Nat.mul_one,one_add_one_eq_two,even_two.neg_one_pow,one_mul,Nat.factorial_succ,
    Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_one,bernoulli2] at H
  have angle (n : ℕ) : Real.cos (2*π*n*u) = Real.cos ((n:ℝ)*s) := by
    rw [show 2*π*n*u = |(n:ℝ)*s| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; dsimp [u]; field_simp]
    exact Real.cos_abs _
  simp only [angle] at H
  have diff := hasSum_zeta_two.sub H
  have eq : π^2/6-(2*π)^2/2/2*(u^2-u+1/6) = π*|s|/2-s^2/4 := by
    dsimp [u]; field_simp [Real.pi_ne_zero]; nlinarith only [sq_abs s,congrArg (· * π^2) (sq_abs s)]
  rw [← eq]
  exact diff.congr_fun (fun n => by ring)

/-- Continuous functional calculus version of the cusp identity. The quadratic
correction is kept exactly rather than hidden in an unspecified remainder. -/
theorem phase_cosine_cfc {A : Type*} [CStarAlgebra A] (x : A) (hx : IsSelfAdjoint x) (h : ℝ) (hh : 0 ≤ h)
    (small : ∀ s ∈ spectrum ℝ x, |h*s| ≤ 2*π) :
    HasSum (fun n : ℕ => cfc (fun s : ℝ => (1-Real.cos ((n:ℝ)*(h*s)))/(n:ℝ)^2) x)
      (cfc (fun s : ℝ => π*(h*|s|)/2 - h^2*s^2/4) x) := by
  let S := spectrum ℝ x
  let F (n : ℕ) : C(S,ℝ) := ⟨fun s => (1-Real.cos ((n:ℝ)*(h*s.val)))/(n:ℝ)^2, by fun_prop⟩
  let G : C(S,ℝ) := ⟨fun s => π*(h*|s.val|)/2-h^2*s.val^2/4, by fun_prop⟩
  have sm : Summable F := (hasSum_zeta_two.summable.mul_left 2).of_norm_bounded (fun n => by
    apply (ContinuousMap.norm_le (F n) (by positivity : 0 ≤ (2:ℝ)*(1/(n:ℝ)^2))).mpr
    intro s
    change |(1-Real.cos _)/(n:ℝ)^2| ≤ _
    rw [abs_div, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)), abs_of_nonneg (sq_nonneg (n:ℝ)),
      ← mul_one_div]
    have hcos : 1-Real.cos ((n:ℝ)*(h*s.val)) ≤ 2 := by linarith only [Real.neg_one_le_cos ((n:ℝ)*(h*s.val))]
    exact mul_le_mul_of_nonneg_right hcos (by positivity))
  have result : ∑' n,F n = G := by
    ext s
    rw [← ContinuousMap.tsum_apply sm]
    simpa only [F,G,ContinuousMap.coe_mk,abs_mul,abs_of_nonneg hh,mul_pow] using (phase_cosine_series (h*s.val) (small s s.property)).tsum_eq
  have lift := (cfcL (R := ℝ) hx).hasSum (result ▸ sm.hasSum : HasSum F G)
  convert lift using 1
  · funext n; rw [cfc_apply _ _ hx (by fun_prop)]; rfl
  · rw [cfc_apply _ _ hx (by fun_prop)]; rfl

/-- Trace evaluation of the single self-adjoint phase, valid for any continuous
real linear functional; in particular it applies directly to every matrix size. -/
theorem phase_variation_linear {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₗ[ℝ] ℝ) (ct : Continuous τ) (x : A) (hx : IsSelfAdjoint x)
    (h : ℝ) (hh : 0 ≤ h) (small : ∀ s ∈ spectrum ℝ x, |h*s| ≤ 2*π) :
    HasSum (fun n : ℕ => (1/2:ℝ)*τ (cfc (fun s : ℝ => (1-Real.cos (((n:ℝ)+1)*(h*s)))/((n:ℝ)+1)^2) x))
      (π*h/4*τ (CFC.abs x) - h^2/8*τ (x^2)) := by
  let L : A →L[ℝ] ℝ := ⟨τ,ct⟩
  have H := (L.hasSum (phase_cosine_cfc x hx h hh small)).mul_left (1/2:ℝ)
  have eqC : cfc (fun s : ℝ => π*(h*|s|)/2-h^2*s^2/4) x = (π*h/2) • CFC.abs x-(h^2/4) • x^2 := by
    have e : (fun s : ℝ => π*(h*|s|)/2-h^2*s^2/4) = fun s => (π*h/2)*‖s‖-(h^2/4)*s^2 := by funext s; rw [Real.norm_eq_abs]; ring
    rw [e,cfc_sub (fun s : ℝ => (π*h/2)*‖s‖) (fun s => h^2/4*s^2) x,cfc_const_mul (π*h/2) (fun s : ℝ => ‖s‖) x,cfc_const_mul (h^2/4) (fun s : ℝ => s^2) x,
      ← CFC.abs_eq_cfc_norm x hx,cfc_pow_id x 2 hx]
  let g (n : ℕ) := (1/2:ℝ)*τ (cfc (fun s : ℝ => (1-Real.cos ((n:ℝ)*(h*s)))/(n:ℝ)^2) x)
  have eq0 : g 0=0 := by simp [g]
  change HasSum (fun n : ℕ => 1/2*τ (cfc (fun s : ℝ => (1-Real.cos (((n:ℝ)+1)*(h*s)))/((n:ℝ)+1)^2) x)) _
  have shifted : HasSum (fun n : ℕ => g (n+1)) (π*h/4*τ (CFC.abs x)-h^2/8*τ (x^2)) := by
    rw [hasSum_nat_add_iff,Finset.sum_range_one,eq0,add_zero]
    change HasSum g (1/2*τ (cfc (fun s : ℝ => π*(h*|s|)/2-h^2*s^2/4) x)) at H
    have eqv : 1/2*τ (cfc (fun s : ℝ => π*(h*|s|)/2-h^2*s^2/4) x) = π*h/4*τ (CFC.abs x)-h^2/8*τ (x^2) := by
      rw [eqC,map_sub,map_smul,map_smul]; simp only [smul_eq_mul]; ring
    exact eqv ▸ H
  simpa only [g,Nat.cast_add,Nat.cast_one] using shifted

/-- The finite-model specialization, with exactly the same normalization. -/
theorem phase_variation (M : FiniteModel) (x : M.algebra.toStarSubalgebra) (hx : IsSelfAdjoint x)
    (h : ℝ) (hh : 0 ≤ h) (small : ∀ s ∈ spectrum ℝ x, |h*s| ≤ 2*π) :
    let τ := realPartTrace M.trace.toLinearMap
    HasSum (fun n : ℕ => (1/2:ℝ)*τ (cfc (fun s : ℝ => (1-Real.cos (((n:ℝ)+1)*(h*s)))/((n:ℝ)+1)^2) x))
      (π*h/4*τ (CFC.abs x) - h^2/8*τ (x^2)) :=
  phase_variation_linear _ (Complex.continuous_re.comp (map_continuous M.trace)) x hx h hh small

end SynchronousBinary.Six.ClockIntegral
