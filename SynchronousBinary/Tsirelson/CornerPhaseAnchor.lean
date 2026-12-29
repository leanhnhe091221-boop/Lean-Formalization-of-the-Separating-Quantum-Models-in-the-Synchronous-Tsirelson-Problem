import SynchronousBinary.Tsirelson.SmoothTraceAnchor

/-! §12.1. Differentiating the anchored spectral primitive needs no
simplicity of the spectrum. The inverse grid obeys a quadratic identity,
and all terms involving its differential cancel under the trace. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace
open Matrix Band Response.Phys Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {μ β z : ℝ}

private theorem trace_cancel (A Y H W : Mat d) (hY : Y - β • (Y*Y) = A) :
    trace ((A*W + H*Y) - (1/2:ℝ) • (Y*W + W*Y) +
      (β/3) • ((Y*Y)*W + (Y*W + W*Y)*Y)) = trace (Y*H) := by
  rw [←hY]
  simp only [Matrix.sub_mul,Matrix.add_mul,smul_mul_assoc,trace_add,trace_sub,trace_smul,smul_eq_mul]
  rw [trace_mul_comm W Y,trace_mul_comm H Y,trace_mul_cycle Y W Y,
    trace_mul_cycle W Y Y,trace_mul_cycle Y W Y]
  ring

theorem anchor_deriv_of_diff (x v : V d)
    (hg : DifferentiableAt ℝ (fun y : V d => cfc (G μ β) (anchor z y)) x)
    (hY : cfc (G μ β) (anchor z x) -
      β • (cfc (G μ β) (anchor z x) * cfc (G μ β) (anchor z x)) = anchor z x - μ • 1) :
    fderiv ℝ (fun y => trace (cfc (primitive μ β) (anchor z y))) x v =
      (1/2:ℝ) * trace (cfc (G μ β) (anchor z x) * v.val) := by
  let A (y : V d) := anchor z y - μ • (1:Mat d)
  let Y (y : V d) := cfc (G μ β) (anchor z y)
  let W := fderiv ℝ Y x
  have ha : HasFDerivAt A ((1/2:ℝ) • (space d).subtypeL) x :=
    ((((space d).subtypeL.hasFDerivAt).const_smul (1/2:ℝ)).const_add
      (z • (1:Mat d))).sub_const (μ • (1:Mat d))
  have hy : HasFDerivAt Y W x := hg.hasFDerivAt
  have hs := hy.mul' hy
  have hp := ((((ha.mul' hy).sub (hs.const_smul (1/2:ℝ))).add
      ((hs.mul' hy).const_smul (β/3))).sub_const (core μ β 0 • (1:Mat d)))
  have ht := (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp x hp
  have hfun : (fun y => trace (cfc (primitive μ β) (anchor z y))) =
      (traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap ∘
        (fun y => A y * Y y - (1/2:ℝ) • (Y y * Y y) +
          (β/3) • (Y y * Y y * Y y) - core μ β 0 • (1:Mat d)) := by
    funext y
    rw [primitive_eval _ _ (anchor_selfadjoint _ _),pow_succ _ 2,sq]
    rfl
  rw [hfun]
  apply Eq.trans (congrArg (fun F : V d →L[ℝ] ℝ => F v) ht.fderiv)
  change trace ((A x * W v + ((1/2:ℝ) • v.val) * Y x) -
    (1/2:ℝ) • (Y x * W v + W v * Y x) +
    (β/3) • ((Y x * Y x) * W v + (Y x * W v + W v * Y x) * Y x)) =
      (1/2:ℝ) * trace (Y x * v.val)
  rw [trace_cancel _ _ _ _ hY,mul_smul_comm,trace_smul,smul_eq_mul]

theorem anchor_deriv (d : ℕ) (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hz : z ∈ Interval) :
    ∀ᶠ p : ℝ × V d in 𝓝 (μ,0), ∀ v : V d,
      fderiv ℝ (fun y => trace (cfc (primitive p.1 β) (anchor z y))) p.2 v =
        (1/2:ℝ) * trace (cfc (G p.1 β) (anchor z p.2) * v.val) := by
  have ht : Tendsto (fun p : ℝ × V d => anchor z p.2 - p.1 • (1:Mat d))
      (𝓝 (μ,0)) (𝓝 ((z-μ) • (1:Mat d))) := by
    have hc : ContinuousAt (fun p : ℝ × V d => anchor z p.2 - p.1 • (1:Mat d)) (μ,0) :=
      (anchor_analytic z (μ,(0:V d))).continuousAt.sub
        (continuousAt_fst.smul (continuousAt_const (y := (1:Mat d))))
    simpa only [anchor,Submodule.coe_zero,smul_zero,add_zero,sub_smul] using hc.tendsto
  filter_upwards [(anchor_G d hm hb hz).eventually_analyticAt,
    ht.eventually (positive_near_scalar d (positive_disc hm hb hz))] with p hg hp
  intro v
  apply anchor_deriv_of_diff
  · have hdc : DifferentiableAt ℝ (fun y : V d => (p.1,y)) p.2 := by fun_prop
    have hc := hg.differentiableAt.comp p.2 hdc
    exact hc
  · rw [shifted_G p.1 β (anchor_selfadjoint z p.2)]
    exact G_matrix_eq ((anchor_selfadjoint z p.2).sub
      ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))) hb.1 hp

end SynchronousBinary.Tsirelson.SmoothTrace
