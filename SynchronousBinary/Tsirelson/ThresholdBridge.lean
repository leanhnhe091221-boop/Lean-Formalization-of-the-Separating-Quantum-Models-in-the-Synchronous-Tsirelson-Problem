import SynchronousBinary.Tsirelson.ThresholdLocal
import SynchronousBinary.Tsirelson.ThresholdVelocity
import SynchronousBinary.Tsirelson.GapMotionChart
import SynchronousBinary.Tsirelson.AppendixAForRoots
/-! From arithmetic specialization on connected physical charts to the full threshold input. -/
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

/-- Arithmetic specialization is needed only near regular, algebraically
independent points of actual physical charts. -/
def ChartArithmetic (n : ℕ) : Prop :=
  ∀ {j : Fin 8 → ℕ} (hj : Legal (Threshold.Physical.dim n) j)
      {x : GapVector} {r : GapVector → Site n → ℝ} {V : GapVector → Rigid.Mat n},
    AlgebraicIndependent ℚ x → FullRank r x →
    ∀ A : InverseChart r (labels hj) (arrayM (physicalWeights n) V (labels hj))
        (arrayR (physicalWeights n) V (labels hj)) x,
      IsConnected A.chart.U → (∀ y ∈ A.chart.U, ∀ᶠ z in 𝓝 (A.params y), FrameAt r V z) →
      Arithmetic A.chart

lemma ChartArithmetic.lines (h : ChartArithmetic n) (hj : Legal (Threshold.Physical.dim n) j)
    (hx : AlgebraicIndependent ℚ x) (hr : FullRank r x) (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y)
    (A : InverseChart r (labels hj) (arrayM (physicalWeights n) V (labels hj))
      (arrayR (physicalWeights n) V (labels hj)) x) :
    Word.Force.Lines (arrayR (physicalWeights n) V (labels hj) x) := by
  obtain ⟨B,hc,hv⟩ := local_chart A hb.eventually_nhds
  have h₁ := h hj hx hr B hc hv
  have h₂ := B.physical_rule (labels_injective hj)
    (fun y hy => (hv y hy).mono fun _ h' => h'.adm.match_weights)
    (fun y hy => by
      have h' := (hv y hy).self_of_nhds
      exact ⟨h'.analytic.continuousAt,h'.orth,h'.eigen⟩)
  have hs := h₂.lines h₁ B.center
  rw [B.R_eq,Function.comp_apply,B.start] at hs
  exact hs

/-- The perturbation argument uses a whole neighborhood of each diagonal
field. The integer slopes and line constants may depend on the point. -/
theorem physicalInput_of_chart (h : ∀ᶠ n in atTop, ChartArithmetic n) :
    PhysicalInputFive := by
  apply physical_input_five_local
  filter_upwards [h,signed_for_roots] with n hn hs j hj
  apply Eventually.of_forall
  intro x p _ hp ha _
  obtain ⟨r,V,hr,he,hroot,hv,han,ho⟩ := hp.diag_rotation ha
  have hb : ∀ᶠ y in 𝓝 (diagPoint p), FrameAt r V y := by
    filter_upwards [ha,han.eventually_analyticAt,ho] with y had hy hh
    exact ⟨had,hy,hh.1,hh.2⟩
  have hc := canonical_arrays_near (labels hj) ha
    (han.eventually_analyticAt.mono fun _ hy => hy.continuousAt)
  have hd := hs p hp ha r hr he hroot hj _ _ hc (diag_array hp hj hv)
  apply directions_of_near hp hj hv hb
  filter_upwards [hd,hc,hb.eventually_nhds.eventually_nhds] with a hchart hcont hframe
  apply goodFive_of_lines
  refine lines_of_frequent ?_ hcont.2.tendsto
  apply (hchart.and_eventually hframe).mono
  rintro y ⟨⟨hy,hrank,⟨A⟩⟩,hb'⟩
  exact hn.lines hj hy hrank hb' A

end Physical
end SynchronousBinary.Tsirelson.Threshold
