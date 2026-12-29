import SynchronousBinary.Tsirelson.ThresholdIndex
import SynchronousBinary.Tsirelson.ArithmeticCoordinates
import Mathlib.Analysis.Normed.Module.Connected
/-! Restriction to a connected open ball in the inverse gap chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open AppendixA
open scoped Classical
variable {n : ℕ} {f : Option (Fin 8) → Rigid.Site n}
  {x : GapVector} {r : GapVector → Rigid.Site n → ℝ} {M R : GapVector → GapArray}

lemma unused_nonempty (hn : 5 ≤ n) (hf : Function.Injective f) : Nonempty (Unused f) := by
  have h := Fintype.card_congr (allSites hf)
  simp only [Fintype.card_option,Fintype.card_sum,Rigid.Site,Fintype.card_fin] at h
  exact Fintype.card_pos_iff.mp (by omega)

/-- Restrict the chart to a connected open ball mapping into a prescribed
physical neighborhood. -/
lemma local_chart (A : InverseChart r f M R x) {P : GapVector → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ B : InverseChart r f M R x, IsConnected B.chart.U ∧
      ∀ y ∈ B.chart.U, P (B.params y) := by
  have ht := (A.analytic _ A.center).continuousAt.tendsto
  rw [A.start] at ht
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (A.chart.isOpen.mem_nhds A.center) (ht.eventually h))
  let V := Metric.ball (selected r f x) δ
  have hv {y : GapVector} (hy : y ∈ V) : y ∈ A.chart.U := (hball hy).1

  let T : GapChart (Unused f) :=
    { A.chart with
      U := V
      isOpen := Metric.isOpen_ball
      mcont := A.chart.mcont.mono (fun _ hy => hv hy)
      rcont := A.chart.rcont.mono (fun _ hy => hv hy)
      gcont := A.chart.gcont.mono (fun _ hy => hv hy)
      positive := fun _ hy => A.chart.positive _ (hv hy)
      unused_pos := fun _ hy => A.chart.unused_pos _ (hv hy)
      signs := fun _ hy => A.chart.signs _ (hv hy) }
  let B : InverseChart r f M R x :=
    { A with
      chart := T
      center := Metric.mem_ball_self hδ
      right := fun _ hy => A.right _ (hv hy)
      analytic := fun _ hy => A.analytic _ (hv hy)
      analyticRoots := fun _ hy => A.analyticRoots _ (hv hy)
      rank := fun _ hy => A.rank _ (hv hy)
      good := fun _ hy => A.good _ (hv hy)
      least := fun _ hy => A.least _ (hv hy) }
  exact ⟨B, Metric.isConnected_ball hδ, fun _ hy => (hball hy).2⟩

lemma lines_at (hn : 5 ≤ n) (hf : Function.Injective f) (A : InverseChart r f M R x)
    (hd : Nonempty A.chart.AlgebraicData) (hv : ChartRule A.chart) :
    Word.Force.Lines (R x) := by
  let := unused_nonempty hn hf
  obtain ⟨D⟩ := hd
  have h := hv.lines D.specializes A.center
  rw [A.R_eq,Function.comp_apply,A.start] at h
  exact h

end Physical
end SynchronousBinary.Tsirelson.Threshold
