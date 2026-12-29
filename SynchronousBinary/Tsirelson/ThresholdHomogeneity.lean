import SynchronousBinary.Tsirelson.ThresholdRescale
import SynchronousBinary.Tsirelson.WordGeneratorSpectralForm
import SynchronousBinary.Tsirelson.WordGeneratorSpectralContract
import SynchronousBinary.Tsirelson.AppendixAAnalyticArrays
import SynchronousBinary.Tsirelson.AppendixAAnalyticChart
/-! Analyticity and degree-one homogeneity of the two physical arrays and all unused gaps. -/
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
  (A : InverseChart r f (arrayM (physicalWeights n) V f) (arrayR (physicalWeights n) V f) x)
  (hb : ∀ y ∈ A.chart.U, ∀ᶠ z in 𝓝 (A.params y), FrameAt r V z)

lemma radial_form (h : AdmissibleAt n x) (t : ℝ) :
    formAt (physicalWeights n) (radial x t) = t • formAt (physicalWeights n) x := by
  rw [formAt,paramsAt,radial_weight h]
  exact Rotation.scale_form _ _ t (x 3) (x 4) (x 5) (x 6) (x 7)

include hb in
lemma analytic_chart :
    AnalyticOnNhd ℝ A.chart.M A.chart.U ∧ AnalyticOnNhd ℝ A.chart.R A.chart.U ∧
    AnalyticOnNhd ℝ A.chart.unused A.chart.U := by
  have he := A.analytic_arrays fun y hy =>
    arrays_analytic f ((hb y hy).mono fun _ h => h.adm.match_weights)
      (hb y hy).self_of_nhds.analytic
  exact ⟨he.1,he.2,A.analytic_unused⟩

include hb in
theorem scale_chart (y : GapVector) (hy : y ∈ A.chart.U) :
    ∀ᶠ t in 𝓝 (1:ℝ), A.chart.M (t • y) = t • A.chart.M y ∧
      A.chart.R (t • y) = t • A.chart.R y ∧ A.chart.unused (t • y) = t • A.chart.unused y := by
  have hs := radial_frame (hb y hy) (A.good y hy).2.1.1
  have hp := radial_params A hy (hs.mono fun _ h => h.1)
  filter_upwards [hs,hp] with t ⟨hr,hv⟩ ht
  have he := radial_form (hb y hy).self_of_nhds.adm t

  simp only [A.M_eq,A.R_eq,A.unused_eq,Function.comp_apply,ht]
  refine ⟨?_,?_,?_⟩
  · funext i j
    simp only [arrayM, hv, he, Rotation.M_smul, Pi.smul_apply,smul_eq_mul]
  · funext i j
    simp only [arrayR, hv, he, Rotation.R_smul, Pi.smul_apply,smul_eq_mul]
  · funext i
    simp only [AppendixA.other, hr, Pi.smul_apply, smul_sub]

end Physical
end SynchronousBinary.Tsirelson.Threshold
