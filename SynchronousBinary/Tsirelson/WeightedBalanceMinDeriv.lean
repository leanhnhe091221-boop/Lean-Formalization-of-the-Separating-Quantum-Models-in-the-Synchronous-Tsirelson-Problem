import SynchronousBinary.Tsirelson.WeightedBalanceMinStep
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A minimizer of the penalized energy is approximately balanced.
This uses a right derivative, so differentiability of the operator norm
or of the inverse norm is unnecessary. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I H : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]

private def residual (w : I → ℝ) (V : I → Submodule ℂ H) (g : H ≃ₗ[ℂ] H) : H →L[ℂ] H :=
  (∑ i, w i • ((V i).map g.toLinearMap).starProjection) - 1

private theorem norm_residual (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : I → Submodule ℂ H) (g : H ≃ₗ[ℂ] H) :
    ‖residual w V g‖ ≤ (∑ i, w i) + 1 := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul,Real.norm_of_nonneg (hw i)]
    exact mul_le_of_le_one_right (hw i) (Submodule.starProjection_norm_le _)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)

private def trial (w : I → ℝ) (V : I → Submodule ℂ H) (g : H ≃ₗ[ℂ] H)
    (Z : H →L[ℂ] H) (t : ℝ) : ℝ :=
  (∑ i, w i * Real.log (((1 + t • Z).toLinearMap.comp
    (g.toLinearMap.comp (V i).subtype)).normDet)) -
    Real.log (((1 + t • Z).toLinearMap.comp g.toLinearMap).normDet)

private theorem trial_deriv (w : I → ℝ) (V : I → Submodule ℂ H) (g : H ≃ₗ[ℂ] H)
    (Z : H →L[ℂ] H) :
    HasDerivAt (trial w V g Z)
      (LinearMap.trace ℂ H ((residual w V g).toLinearMap * Z.toLinearMap)).re 0 := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (volume_deriv g (V i) Z).const_mul (w i))).fun_sub (det_deriv g Z)
  convert! h using 1
  simp only [residual,ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_smul,ContinuousLinearMap.toLinearMap_one,
    sub_mul,one_mul,Finset.sum_mul,smul_mul_assoc,map_sub,map_sum,LinearMap.map_smul_of_tower,
    Complex.sub_re,Complex.re_sum,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

private theorem first_variation (w : I → ℝ) (V : I → Submodule ℂ H) (δ : ℝ) (hδ : 0 < δ)
    (g : H ≃ₗ[ℂ] H)
    (hg : ∀ f : H ≃ₗ[ℂ] H, energy w V g + 6 * δ * radius g ≤ energy w V f + 6 * δ * radius f)
    (Z : H →L[ℂ] H) :
    0 ≤ (LinearMap.trace ℂ H ((residual w V g).toLinearMap * Z.toLinearMap)).re +
      6 * δ * ‖Z‖ := by
  have hL : HasDerivAt (fun t : ℝ => Real.log (1 - t * ‖Z‖)) (-‖Z‖) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const ‖Z‖).const_sub 1).log (by simp)
  have h := (trial_deriv w V g Z).fun_sub (hL.const_mul (6 * δ))
  rw [mul_neg,sub_neg_eq_add] at h
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).2
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 1 - t * ‖Z‖ := by
    have hc : Continuous (fun t : ℝ => 1 - t * ‖Z‖) := by fun_prop
    exact (hc.continuousWithinAt (x := (0:ℝ))).eventually (lt_mem_nhds (by simp))
  filter_upwards [hp,self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  rw [slope_def_field,sub_zero]
  apply div_nonneg _ ht'.le
  have he : trial w V g Z 0 = energy w V g := by
    unfold trial
    rw [zero_smul,add_zero]
    rfl
  obtain ⟨f,hf,hr⟩ := left_step g Z t ht'.le ht
  have htE : trial w V g Z t = energy w V f := by
    unfold energy
    rw [hf]
    rfl
  rw [he,htE,zero_mul,sub_zero,Real.log_one,mul_zero,sub_zero]
  linarith [hg f,mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 6*δ)]

theorem balance_of_min (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (V : I → Submodule ℂ H)
    (δ : ℝ) (hδ : 0 < δ) (g : H ≃ₗ[ℂ] H)
    (hg : ∀ f : H ≃ₗ[ℂ] H, energy w V g + 6 * δ * radius g ≤ energy w V f + 6 * δ * radius f) :
    let R : H →L[ℂ] H := (∑ i, w i • ((V i).map g.toLinearMap).starProjection) - 1
    (LinearMap.trace ℂ H (R.toLinearMap * R.toLinearMap)).re ≤ 6 * δ * ((∑ i, w i) + 1) := by
  have h := first_variation w V δ hδ g hg (-residual w V g)
  rw [ContinuousLinearMap.toLinearMap_neg,mul_neg,map_neg,Complex.neg_re,norm_neg] at h
  rw [neg_add_eq_sub] at h
  exact (sub_nonneg.mp h).trans
    (mul_le_mul_of_nonneg_left (norm_residual w hw V g) (by positivity))

end SynchronousBinary.Tsirelson.Weighted.Balance
