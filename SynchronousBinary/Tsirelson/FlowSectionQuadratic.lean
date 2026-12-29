import SynchronousBinary.Tsirelson.FlowSectionBounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Local quadratic control of the remainder in a finite family of real
analytic maps on a Banach space. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open Filter Topology
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem quadratic_remainder {f : E → F} (h : AnalyticAt ℝ f 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 (0:E),
      ‖f x - f 0 - fderiv ℝ f 0 x‖ ≤ K * ‖x‖^2 := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨K,hK,hb⟩ := (hp.isBigO_sub_partialSum_pow 2).exists_pos
  refine ⟨K,hK,?_⟩
  filter_upwards [hb.bound] with x hx
  have hsum : p.partialSum 2 x = f 0 + fderiv ℝ f 0 x := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
      hp.coeff_zero, hp.fderiv_eq, continuousMultilinearCurryFin1_apply]
    congr 2
  rw [zero_add, hsum, ← sub_sub, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hx
  exact hx

theorem quadratic_family {ι : Type*} [Finite ι] (f : ι → E → F)
    (h : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 (0:E), ∀ i,
      ‖f i x - f i 0 - fderiv ℝ (f i) 0 x‖ ≤ K * ‖x‖^2 := by
  choose C _ hC using fun i => quadratic_remainder (h i)
  obtain ⟨K,hK⟩ := (Set.finite_range C).bddAbove
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    eventually_all.mpr fun i => ?_⟩
  filter_upwards [hC i] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right
    ((hK (Set.mem_range_self i)).trans (le_max_left _ _)) (sq_nonneg _))

end SynchronousBinary.Tsirelson.Response.Flow
