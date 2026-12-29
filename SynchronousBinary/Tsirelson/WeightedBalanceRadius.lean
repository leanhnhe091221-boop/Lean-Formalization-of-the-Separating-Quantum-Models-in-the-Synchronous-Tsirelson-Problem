import SynchronousBinary.Tsirelson.WeightedBalanceMinor
import SynchronousBinary.Tsirelson.WeightedBalanceMin

/-! Logarithms of singular values and the radius of an invertible map. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
open Module LinearMap
set_option maxHeartbeats 450000

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem singular_positive (g : H ≃ₗ[ℂ] H) (i : idx H) :
    0 < g.toLinearMap.singularValues i :=
  g.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp g.injective i i.isLt

def logs (g : H ≃ₗ[ℂ] H) (i : idx H) := Real.log (g.toLinearMap.singularValues i)

theorem logs_antitone (g : H ≃ₗ[ℂ] H) : Antitone (logs g) := by
  intro i j hij
  exact Real.log_le_log (singular_positive g j) (g.toLinearMap.singularValues_antitone hij)

theorem logs_total (g : H ≃ₗ[ℂ] H) :
    ∑ i, logs g i = Real.log g.toLinearMap.normDet := by
  rw [LinearMap.normDet_eq_prod_singularValues,← Fin.prod_univ_eq_prod_range,
    Real.log_prod (fun i _ => (singular_positive g i).ne')]
  rfl

theorem radius_nonneg (g : H ≃ₗ[ℂ] H) : 0 ≤ radius g :=
  Real.log_nonneg (le_max_left ..)

theorem logs_bounded (g : H ≃ₗ[ℂ] H) (i : idx H) :
    |logs g i| ≤ radius g := by
  let v := axis g.toLinearMap i
  have hv : ‖v‖ = 1 := (axis g.toLinearMap).orthonormal.1 i
  have he : ‖g v‖ = g.toLinearMap.singularValues i := singular_norm g.toLinearMap i
  apply abs_le.mpr
  constructor
  · rw [neg_le, logs, ← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr (singular_positive _ _))
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    apply (inv_le_iff_one_le_mul₀ (singular_positive g i)).mpr
    have h := g.symm.toLinearMap.toContinuousLinearMap.le_opNorm (g v)
    change ‖g.symm (g v)‖ ≤ _ at h
    simpa only [LinearEquiv.symm_apply_apply,hv,he] using h
  · apply Real.log_le_log (singular_positive g i)
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    have h := g.toLinearMap.toContinuousLinearMap.le_opNorm v
    change ‖g v‖ ≤ _ at h
    simpa only [hv,he,mul_one] using h

theorem logs_minor (g : H ≃ₗ[ℂ] H) (V : Submodule ℂ H) (s : idx V → idx H)
    (hs : Function.Injective s)
    (hm : 0 < ‖(minor V (axis g.toLinearMap ∘ s)).det‖) :
    (∑ j, logs g (s j)) + Real.log ‖(minor V (axis g.toLinearMap ∘ s)).det‖ ≤
    Real.log (g.toLinearMap.comp V.subtype).normDet := by
  have hp : 0 < ∏ i, g.toLinearMap.singularValues (s i) :=
    Finset.prod_pos fun i _ => singular_positive _ _
  have h := Real.log_le_log (mul_pos hp hm) (minor_le g V s hs)
  rw [Real.log_mul hp.ne' hm.ne',Real.log_prod (fun i _ => (singular_positive g (s i)).ne')] at h
  exact h

end SynchronousBinary.Tsirelson.Weighted.Balance
