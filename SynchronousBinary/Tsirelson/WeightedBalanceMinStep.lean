import SynchronousBinary.Tsirelson.WeightedBalanceMin

/-! Small left perturbations of an invertible map and a one-sided bound
on the change of the logarithmic radius. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Balance
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
private theorem step_norm (Z : H →L[ℂ] H) (t : ℝ) (ht : 0 ≤ t) (h : 0 < 1 - t * ‖Z‖)
    (x : H) :
    ‖x‖ * (1 - t * ‖Z‖) ≤ ‖x + t • Z x‖ ∧ ‖x + t • Z x‖ * (1 - t * ‖Z‖) ≤ ‖x‖ := by
  have hs : ‖t • Z x‖ ≤ (t * ‖Z‖) * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Z.le_opNorm x) ht
  constructor
  · refine le_trans ?_ (norm_sub_le_norm_add x (t • Z x))
    linarith
  have hu : ‖x + t • Z x‖ ≤ (1 + t * ‖Z‖) * ‖x‖ := by
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hs)
  refine (mul_le_mul_of_nonneg_right hu h.le).trans ?_
  calc (1 + t * ‖Z‖) * ‖x‖ * (1 - t * ‖Z‖)
    _ = ‖x‖ - (t * ‖Z‖)^2 * ‖x‖ := by ring
    _ ≤ ‖x‖ := sub_le_self _ (by positivity)

theorem left_step (g : H ≃ₗ[ℂ] H) (Z : H →L[ℂ] H) (t : ℝ) (ht : 0 ≤ t)
    (h : 0 < 1 - t * ‖Z‖) :
    ∃ f : H ≃ₗ[ℂ] H, f.toLinearMap = (1 + t • Z).toLinearMap.comp g.toLinearMap ∧
      radius f ≤ radius g - Real.log (1 - t * ‖Z‖) := by
  let L := (1 + t • Z).toLinearMap
  have hinj : Function.Injective L := by
    intro x y hxy
    have hz : (x-y) + t • Z (x-y) = 0 := by
      change L (x-y) = 0
      rw [map_sub,hxy,sub_self]
    have hh := (step_norm Z t ht h (x-y)).1
    rw [hz,norm_zero] at hh
    by_contra hne
    exact (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) h).not_ge hh
  let f := g.trans (LinearEquiv.ofBijective L ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩)
  have hf (x : H) : f x = g x + t • Z (g x) := rfl
  let B := max 1 (max ‖g.toLinearMap.toContinuousLinearMap‖ ‖g.symm.toLinearMap.toContinuousLinearMap‖)
  have hB : 1 ≤ B := le_max_left _ _
  have hp : 0 < B := zero_lt_one.trans_le hB
  have hg (x : H) : ‖g x‖ ≤ B * ‖x‖ :=
    (g.toLinearMap.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have hgi (x : H) : ‖x‖ ≤ B * ‖g x‖ := by
    have hh : ‖g.symm (g x)‖ ≤ B * ‖g x‖ :=
      (g.symm.toLinearMap.toContinuousLinearMap.le_opNorm (g x)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
    simpa using hh
  refine ⟨f,rfl,?_⟩
  change radius f ≤ Real.log B - Real.log _
  rw [←Real.log_div hp.ne' h.ne']
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  refine max_le ((le_div_iff₀ h).mpr ?_) (max_le ?_ ?_)
  · rw [one_mul]
    exact (sub_le_self _ (by positivity)).trans hB
  · apply ContinuousLinearMap.opNorm_le_bound _ (div_pos hp h).le
    intro x
    change ‖f x‖ ≤ _
    rw [hf,div_mul_eq_mul_div,le_div_iff₀ h]
    exact (step_norm Z t ht h (g x)).2.trans (hg x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (div_pos hp h).le
    intro y
    change ‖f.symm y‖ ≤ _
    rw [div_mul_eq_mul_div,le_div_iff₀ h]
    have hs : ‖g (f.symm y)‖ * (1-t*‖Z‖) ≤ ‖y‖ := by
      have hh := (step_norm Z t ht h (g (f.symm y))).1
      rwa [←hf,f.apply_symm_apply] at hh
    refine (mul_le_mul_of_nonneg_right (hgi (f.symm y)) h.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs hp.le

end SynchronousBinary.Tsirelson.Weighted.Balance
