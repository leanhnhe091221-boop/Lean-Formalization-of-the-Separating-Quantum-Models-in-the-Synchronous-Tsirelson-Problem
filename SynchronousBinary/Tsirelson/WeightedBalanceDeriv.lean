import SynchronousBinary.Tsirelson.WeightedBalanceDerivGram

/-! Log-volume derivative for the balancing functional.
The perturbation may be arbitrary, and no positive dimension is needed. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private theorem log_square_deriv {f : ℝ → ℝ} {v : ℝ} (hf : f 0 ≠ 0)
    (hd : HasDerivAt (fun t => f t ^ 2) (2 * v * f 0 ^ 2) 0) :
    HasDerivAt (fun t => Real.log (f t)) v 0 := by
  have h := (hd.log (pow_ne_zero 2 hf)).div_const 2
  have he (t : ℝ) : Real.log (f t ^ 2) / 2 = Real.log (f t) := by
    rw [Real.log_pow]
    push_cast
    ring
  simpa only [he,mul_div_cancel_right₀ _ (pow_ne_zero 2 hf),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem normDet_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] H) (hf : Function.Injective f)
    (Z : H →L[ℂ] H) :
    HasDerivAt (fun t : ℝ => Real.log (((1 + t • Z).toLinearMap.comp f).normDet))
      (LinearMap.trace ℂ H (f.range.starProjection.toLinearMap * Z.toLinearMap)).re 0 := by
  have h0 : ((1 + (0:ℝ) • Z).toLinearMap.comp f).normDet = f.normDet := by
    rw [zero_smul,add_zero]
    rfl
  have hn : f.normDet ≠ 0 := (f.normDet_ne_zero_tfae.out 4 0).mp hf
  apply log_square_deriv (h0 ▸ hn : ((1 + (0:ℝ) • Z).toLinearMap.comp f).normDet ≠ 0)
  rw [h0]
  simp only [LinearMap.normDet_comp,mul_pow]
  exact (normDet_restrict_sq_deriv f.range Z).mul_const _

theorem volume_deriv (g : H ≃ₗ[ℂ] H) (V : Submodule ℂ H) (Z : H →L[ℂ] H) :
    HasDerivAt (fun t : ℝ =>
      Real.log (((1 + t • Z).toLinearMap.comp (g.toLinearMap.comp V.subtype)).normDet))
      (LinearMap.trace ℂ H ((V.map g.toLinearMap).starProjection.toLinearMap * Z.toLinearMap)).re 0 := by
  have h := normDet_deriv (g.toLinearMap.comp V.subtype)
    (g.injective.comp V.subtype_injective) Z
  have he : (g.toLinearMap.comp V.subtype).range = V.map g.toLinearMap := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rwa [congrArg (fun W : Submodule ℂ H => W.starProjection) he] at h

theorem det_deriv (g : H ≃ₗ[ℂ] H) (Z : H →L[ℂ] H) :
    HasDerivAt (fun t : ℝ => Real.log (((1 + t • Z).toLinearMap.comp g.toLinearMap).normDet))
      (LinearMap.trace ℂ H Z.toLinearMap).re 0 := by
  have h := normDet_deriv g.toLinearMap g.injective Z
  rw [congrArg (fun W : Submodule ℂ H => W.starProjection) g.range,
    Submodule.starProjection_top'] at h
  exact h

end SynchronousBinary.Tsirelson.Weighted.Balance
