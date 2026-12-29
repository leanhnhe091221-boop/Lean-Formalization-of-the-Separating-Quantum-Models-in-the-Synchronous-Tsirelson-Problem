import SynchronousBinary.Tsirelson.ThresholdBridge
import SynchronousBinary.Tsirelson.ThresholdHomogeneity
import SynchronousBinary.Tsirelson.PermuteChartPhysical
import SynchronousBinary.Tsirelson.PermuteChartEqual
import SynchronousBinary.Tsirelson.GapIndependentRelativeGeneric
import SynchronousBinary.Tsirelson.ArithmeticHypotheses
/-! The physical inverse chart satisfies the generic algebraic hypotheses of Appendix A. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open AppendixA Matrix Rigid
open scoped Matrix.Norms.L2Operator Classical
variable {n : ℕ} {x : GapVector} {j : Fin 8 → ℕ} {p : Weights n}
  {r : GapVector → Site n → ℝ} {V : GapVector → Rigid.Mat n}

variable {f : Option (Fin 8) → Site n}

/-- At every independent gap vector on the chart, both degree obstructions,
the unused-label relation and algebraicity hold simultaneously. -/
theorem generic_input (hn : 40 ≤ n) (hf : Function.Injective f)
    (A : InverseChart r f (arrayM (physicalWeights n) V f) (arrayR (physicalWeights n) V f) x)
    (hb : ∀ y ∈ A.chart.U, ∀ᶠ z in 𝓝 (A.params y), FrameAt r V z)
    (y : GapVector) (hy : y ∈ A.chart.U) (hi : AlgebraicIndependent ℚ y) :
    A.chart.GenericInput y := by
  have h := (hb y hy).self_of_nhds
  have hw := h.adm.match_weights
  have ho : V (A.params y) * (V (A.params y))ᵀ = 1 := mul_eq_one_comm.mp h.orth
  have he : physicalK (physicalWeights n (A.params y)) (pad8 (A.params y)) * V (A.params y) =
      V (A.params y) * diagonal (r (A.params y)) := by
    rw [← Weights.field_appendix]
    exact h.eigen
  have hc := A.physical_coefficients hy hi hw ho he
  refine ⟨A.relative_normalized hy hi hw ho he, A.unused_equal hy hi hn hf, ?_, ?_, ?_⟩
  · intro P Q hQ hPQ
    exact A.unused_degree (P := P) hy hi hn hf hQ hPQ
  · intro i hi7
    exact A.coeffAt_ne hy hc hi7
  · intro i j P Q hij hi7 hj7 hP hQ hPQ
    exact A.ratio_degree hy hi hn hf hc hij hi7 hj7 hP hQ hPQ

/-- Apply the primitive-coordinate construction to the physical charts. -/
theorem charts_of_generic
    (assemble : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (T : GapChart κ),
      IsConnected T.U → AnalyticOnNhd ℝ T.M T.U → AnalyticOnNhd ℝ T.R T.U →
      AnalyticOnNhd ℝ T.unused T.U →
      (∀ y ∈ T.U, ∀ᶠ t in 𝓝 (1:ℝ), T.M (t • y) = t • T.M y ∧
        T.R (t • y) = t • T.R y ∧ T.unused (t • y) = t • T.unused y) →
      (∀ y ∈ T.U, AlgebraicIndependent ℚ y → T.GenericInput y) →
      Nonempty T.AlgebraicData) :
    ∀ᶠ n in atTop, ChartArithmetic n := by
  filter_upwards [eventually_ge_atTop 40] with n hn
  intro j hj x r V hx hr A hc hb
  have hf := labels_injective hj
  let := unused_nonempty (by omega : 5 ≤ n) hf
  obtain ⟨hM,hR,hu⟩ := analytic_chart A hb
  obtain ⟨D⟩ := assemble A.chart hc hM hR hu (scale_chart A hb) (generic_input hn hf A hb)
  exact D.specializes

end Physical
end SynchronousBinary.Tsirelson.Threshold
