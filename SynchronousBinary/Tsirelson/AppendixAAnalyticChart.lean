import SynchronousBinary.Tsirelson.AppendixAChart

/-! Analyticity transported along the inverse branch of the gap map.
The unused labels depend on the same branch as the eight chosen labels. -/
noncomputable section
set_option maxHeartbeats 650000
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology Word
open scoped Classical
variable {n : ℕ} {x : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n} {M R : GapVector → GapArray}

theorem InverseChart.analytic_unused (A : InverseChart r f M R x) :
    AnalyticOnNhd ℝ A.chart.unused A.chart.U := by
  rw [A.unused_eq]
  intro z hz
  have hc := (A.analyticRoots z hz).comp (A.analytic z hz)
  have ha (i : Rigid.Site n) : AnalyticAt ℝ (fun y => r (A.params y) i) z :=
    ((ContinuousLinearMap.proj i : (Rigid.Site n → ℝ) →L[ℝ] ℝ).analyticAt _).comp hc
  exact AnalyticAt.pi (f := fun j y => other r f (A.params y) j)
    (fun j => (ha j.val).sub (ha (f none)))

theorem InverseChart.analytic_arrays (A : InverseChart r f M R x)
    (h : ∀ z ∈ A.chart.U, AnalyticAt ℝ M (A.params z) ∧ AnalyticAt ℝ R (A.params z)) :
    AnalyticOnNhd ℝ A.chart.M A.chart.U ∧ AnalyticOnNhd ℝ A.chart.R A.chart.U := by
  rw [A.M_eq,A.R_eq]
  exact ⟨fun z hz => (h z hz).1.comp (A.analytic z hz),
    fun z hz => (h z hz).2.comp (A.analytic z hz)⟩

end SynchronousBinary.Tsirelson.AppendixA
