import SynchronousBinary.Tsirelson.SmoothTraceMatrix

/-! Joint analyticity in the grid displacement and scalar transversal
at the unperturbed minimizer of §12.1. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open Matrix Band Response.Phys
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {μ β z : ℝ}

def anchor (z : ℝ) (x : V d) : Mat d := z • (1:Mat d) + (1/2:ℝ) • x.val

theorem anchor_selfadjoint (z : ℝ) (x : V d) : IsSelfAdjoint (anchor z x) := by
  rw [←Matrix.isHermitian_iff_isSelfAdjoint,Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [anchor,symm]

theorem anchor_analytic (z : ℝ) (x : ℝ × V d) :
    AnalyticAt ℝ (fun p : ℝ × V d => anchor z p.2) x := by
  have h : AnalyticAt ℝ (fun p : ℝ × V d => p.2.val) x :=
    ((space d).subtypeL.analyticAt _).comp ((ContinuousLinearMap.snd ℝ ℝ (V d)).analyticAt _)
  unfold anchor
  fun_prop

theorem anchor_G (d : ℕ) (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hz : z ∈ Interval) :
    AnalyticAt ℝ (fun p : ℝ × V d => cfc (G p.1 β) (anchor z p.2)) (μ,0) :=
  analytic_G (c := z) (anchor_analytic z _) (ContinuousLinearMap.fst ℝ ℝ (V d) |>.analyticAt _)
    (continuous_iff_continuousAt.mpr (fun x => (anchor_analytic _ x).continuousAt))
    continuous_fst (fun x => anchor_selfadjoint _ x.2) (by simp [anchor])
    hb.1 (positive_disc hm hb hz)

theorem anchor_primitive (d : ℕ) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ Interval) :
    AnalyticAt ℝ (fun p : ℝ × V d => cfc (primitive p.1 β) (anchor z p.2)) (μ,0) :=
  analytic_primitive (c := z) (anchor_analytic z _)
    (ContinuousLinearMap.fst ℝ ℝ (V d) |>.analyticAt _)
    (continuous_iff_continuousAt.mpr (fun x => (anchor_analytic _ x).continuousAt))
    continuous_fst (fun x => anchor_selfadjoint _ x.2) (by simp [anchor])
    hb.1 (positive_disc hm hb hz) (positive_disc hm hb (by norm_num [Interval]))

theorem anchor_trace (d : ℕ) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ Interval) :
    AnalyticAt ℝ (fun p : ℝ × V d => trace (cfc (primitive p.1 β) (anchor z p.2))) (μ,0) :=
  ((Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.analyticAt _).comp
    (anchor_primitive d hm hb hz)

end SynchronousBinary.Tsirelson.SmoothTrace
