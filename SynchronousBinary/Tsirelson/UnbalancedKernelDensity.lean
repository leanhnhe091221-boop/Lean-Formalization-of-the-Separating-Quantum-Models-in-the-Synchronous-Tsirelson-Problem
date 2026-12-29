import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The generic injectivity step for the kernel condition in Proposition 3.3. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.FourSubspaces

/-- Postcompose by a left inverse at the all-ones weight.  In fixed bases the resulting
determinant is analytic and equals one there, so its nonvanishing locus is open dense. -/
theorem generic_injective {U W : Type}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : (Fin 6 → ℝ) → U →ₗ[ℂ] W) (T₀ : U →ₗ[ℂ] W) (Tᵢ : Fin 6 → U →ₗ[ℂ] W)
    (hlin : ∀ a, T a = T₀ + ∑ i, (a i : ℂ) • Tᵢ i)
    (h1 : Function.Injective (T 1)) :
    ∃ S : Set (Fin 6 → ℝ), IsOpen S ∧ Dense S ∧ ∀ a ∈ S, Function.Injective (T a) := by
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective (T 1) (LinearMap.ker_eq_bot.mpr h1)
  let d (a : Fin 6 → ℝ) := LinearMap.det (R.comp (T a))
  have hd : d 1 = 1 := by
    unfold d
    rw [hR]
    change LinearMap.det (1 : Module.End ℂ U) = 1
    exact map_one _
  have ha : AnalyticOnNhd ℝ d Set.univ := by
    let b := Module.finBasis ℂ U
    have hc (a : Fin 6 → ℝ) : R.comp (T a) =
        R.comp T₀ + ∑ i, (a i : ℂ) • R.comp (Tᵢ i) := by
      ext x
      simp only [hlin, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_add, map_sum, map_smul]
    intro x _
    simp only [d, ← LinearMap.det_toMatrix b, Matrix.det_apply']
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul ?_
    refine Finset.analyticAt_fun_prod _ fun i _ => ?_
    simp only [hc, map_add, map_sum, map_smul, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine analyticAt_const.fun_add (Finset.analyticAt_fun_sum _ fun j _ => ?_)
    have hj : AnalyticAt ℝ (fun a : Fin 6 → ℝ => (a j : ℂ)) x :=
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : (Fin 6 → ℝ) →L[ℝ] ℝ)).analyticAt x
    exact hj.fun_mul analyticAt_const
  refine ⟨{a | d a ≠ 0}, isOpen_ne_fun (continuousOn_univ.mp ha.continuousOn) continuous_const,
    ?_, ?_⟩
  · apply dense_iff_inter_open.mpr
    rintro O ho ⟨x, hx⟩
    by_contra he
    have hz : d = fun _ => 0 := by
      apply ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := x)
      filter_upwards [ho.mem_nhds hx] with a ha'
      exact by_contra fun h => he ⟨a, ha', h⟩
    exact one_ne_zero (hd.symm.trans (congrFun hz 1))
  · intro a h
    have hu : IsUnit (R.comp (T a)) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have hi := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)
    exact fun _ _ he => hi (congrArg R he)

end SynchronousBinary.Tsirelson.FourSubspaces
