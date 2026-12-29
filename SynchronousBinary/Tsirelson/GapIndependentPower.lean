import SynchronousBinary.Tsirelson.GapIndependentDegree
import SynchronousBinary.Tsirelson.ArithmeticMinpoly

/-! Power coordinates over the parameter field after scaling the primitive
element by a nonzero coefficient. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

open Polynomial IntermediateField
set_option maxHeartbeats 480000

theorem relative_power {z : GapVector} (hz : AlgebraicIndependent ℚ z)
    {θ : ℝ} (hθ : IsAlgebraic (relativeField z) θ)
    {b : ℝ} (hb : b ∈ parameterField (invGaps z)) (hb' : b ≠ 0) {v : ℝ}
    (hv : v ∈ IntermediateField.adjoin (parameterField (invGaps z)) ({θ} : Set ℝ)) :
    ∃ p : Polynomial (parameterField (invGaps z)),
      p.natDegree < (minpoly (relativeField z) θ).natDegree ∧
        Polynomial.aeval (b * θ) p = v := by
  let K := parameterField (invGaps z)
  have hd : (minpoly (relativeField z) θ).natDegree = (minpoly K θ).natDegree :=
    relative_minpoly_degree hz hθ
  rw [hd]
  have hpos : 0 < (minpoly K θ).natDegree := hd ▸ minpoly.natDegree_pos hθ.isIntegral
  have ht : IsIntegral K θ := minpoly.ne_zero_iff.mp <| by
    intro h
    rw [h, natDegree_zero] at hpos
    exact lt_irrefl _ hpos
  have hv' : v ∈ Algebra.adjoin K {θ} := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (by simp [ht.isAlgebraic])]
    exact hv
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hv'
  obtain ⟨q,hq⟩ := hv'
  let t : K := ⟨b,hb⟩
  have hn : t ≠ 0 := fun h => hb' (congrArg Subtype.val h)
  refine ⟨(q %ₘ (minpoly K θ)).comp (C t⁻¹ * X), ?_, ?_⟩
  · rw [natDegree_comp, natDegree_C_mul (inv_ne_zero hn), natDegree_X, mul_one]
    exact natDegree_modByMonic_lt q (minpoly.monic ht) (by
      intro h
      rw [h, natDegree_one] at hpos
      exact lt_irrefl _ hpos)
  · rw [aeval_comp, _root_.map_mul, aeval_C, aeval_X]
    change aeval (b⁻¹ * (b * θ)) (q %ₘ minpoly K θ) = v
    rw [inv_mul_cancel_left₀ hb', minpoly.aeval_modByMonic_minpoly]
    exact hq

end SynchronousBinary.Tsirelson.Word
