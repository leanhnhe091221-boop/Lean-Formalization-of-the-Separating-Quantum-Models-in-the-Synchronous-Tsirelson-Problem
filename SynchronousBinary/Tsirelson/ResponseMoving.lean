import SynchronousBinary.Tsirelson.ResponseCritical
import SynchronousBinary.Tsirelson.ResponseAnchor
import SynchronousBinary.Tsirelson.SmoothTraceAnchor
import SynchronousBinary.Tsirelson.ContrastJoint

/-! The joint analytic anchor for the entire smooth part of (11.7).
Its displacement when κ vanishes is independent of the grid center. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem implicit_at {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F : P × W → W) (q : P) (ha : AnalyticAt ℝ F (q,0)) (h : ∀ x, F (q,x) = x) :
    ∃ a : P → W, a q = 0 ∧ AnalyticAt ℝ a q ∧
      (∀ᶠ p in 𝓝 q, F (p,a p) = 0) ∧
      (∀ᶠ z in 𝓝 (q,(0:W)), F z = 0 → z.2 = a z.1) := by
  let H := fun z : P × W => F (z.1+q,z.2)
  have hh : AnalyticAt ℝ H 0 := by
    have hj := (((ContinuousLinearMap.fst ℝ P W).analyticAt 0).add
      (analyticAt_const (v := q))).prod ((ContinuousLinearMap.snd ℝ P W).analyticAt 0)
    exact AnalyticAt.comp (g := F) (f := fun z : P × W => (z.1+q,z.2))
      (by simpa using! ha) hj
  have hz : H 0 = 0 := by simp [H,h]
  have hd (w : W) : fderiv ℝ H 0 (0,w) = w := by
    let j := ContinuousLinearMap.inr ℝ P W
    have hj : HasFDerivAt H (fderiv ℝ H 0) (j 0) := by
      rw [map_zero]
      exact hh.hasStrictFDerivAt.hasFDerivAt
    have he : H ∘ j = id := by funext w; simp [H,j,h]
    have hm := hj.comp (0:W) j.hasFDerivAt
    rw [he] at hm
    exact DFunLike.congr_fun (hm.unique (hasFDerivAt_id _)) w
  obtain ⟨g,hg,ha',_,hg',hu⟩ := implicit_zero H (ContinuousLinearEquiv.refl ℝ W)
    hh hz hd
  have ht : Tendsto (fun p => p - q) (𝓝 q) (𝓝 0) := by
    simpa using! (continuous_id.sub continuous_const : Continuous (fun p => p-q)).tendsto q
  refine ⟨fun p => g (p-q),by simp [hg],?_,?_,?_⟩
  · exact AnalyticAt.comp (g := g) (f := fun p => p-q)
      (by simpa using! ha') (analyticAt_id.sub analyticAt_const)
  · filter_upwards [ht.eventually hg'] with p hp
    simpa [H] using! hp
  · have ht' : Tendsto (fun z : P × W => (z.1-q,z.2)) (𝓝 (q,0)) (𝓝 0) :=
      (ht.comp (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto _)
    filter_upwards [ht'.eventually hu] with z h'
    intro he
    exact h' (by simpa [H] using! he)

variable {d n : ℕ} {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}
variable {μ β z : ℝ}

abbrev Grid := Edges × ℝ × ℝ

def spectralGradient (z β : ℝ) (μ : ℝ) (x : V d) :=
  cfc (SmoothTrace.G μ β) (SmoothTrace.anchor z x)

def equation (L : Fin 4 → V d → Mat d) (z β : ℝ) (r : Grid × V d) : V d :=
  r.2 + grad (score r.1.1 L) r.2 +
    (2:ℝ) • project d ((-r.1.2.1) • spectralGradient z β r.1.2.2 r.2)

theorem grad_zero_score (L : Fin 4 → V d → Mat d) (x : V d) : grad (score 0 L) x = 0 := by
  have hs : score 0 L = fun _ => 0 := by
    funext y
    simp [score,symScore]
  simp [grad,hs]

theorem zero_equation (L : Fin 4 → V d → Mat d) (x : V d) :
    equation L z β ((0,0,μ),x) = x := by
  simp [equation,grad_zero_score]

theorem Section.equation_analytic (h : Section n L) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ SmoothTrace.Interval) :
    AnalyticAt ℝ (equation L z β) ((0,0,μ),0) := by
  let D := V (2*n+1)
  let q : Grid × D := ((0,0,μ),0)
  let p := ContinuousLinearMap.fst ℝ Grid D
  let r := (ContinuousLinearMap.snd ℝ Edges (ℝ × ℝ)).comp p
  have hx := (ContinuousLinearMap.snd ℝ Grid D).analyticAt q
  have hc := ((ContinuousLinearMap.fst ℝ Edges (ℝ × ℝ)).comp p).analyticAt q
  have hk := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp r).analyticAt q
  have hu := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp r).analyticAt q
  have hg : AnalyticAt ℝ (fun t : Grid × D => grad (score t.1.1 L) t.2) q :=
    AnalyticAt.comp (g := fun z : Edges × D => grad (score z.1 L) z.2)
      (f := fun t : Grid × D => (t.1.1,t.2)) (h.joint_grad 0) (hc.prod hx)
  have ht : AnalyticAt ℝ (fun t : Grid × D => spectralGradient z β t.1.2.2 t.2) q :=
    AnalyticAt.comp (g := fun p : ℝ × D => spectralGradient z β p.1 p.2)
      (f := fun t : Grid × D => (t.1.2.2,t.2))
      (SmoothTrace.anchor_G _ hm hb hz) (hu.prod hx)
  have ha := (((project (2*n+1)).toContinuousLinearMap).analyticAt _).comp (hk.neg.smul ht)
  exact (hx.add hg).add ((analyticAt_const (v := (2:ℝ))).smul ha)

theorem Section.branch (h : Section n L) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ SmoothTrace.Interval) :
    ∃ a : Grid → V (2*n+1), a (0,0,μ) = 0 ∧ AnalyticAt ℝ a (0,0,μ) ∧
      (∀ᶠ p in 𝓝 (0,0,μ), equation L z β (p,a p) = 0) ∧
      (∀ᶠ r in 𝓝 ((0,0,μ),0), equation L z β r = 0 → r.2 = a r.1) :=
  implicit_at _ _ (h.equation_analytic hm hb hz) (zero_equation L)


theorem Section.moving_anchor (h : Section n L) (hm : μ ∈ Set.Icc (0:ℝ) 1)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : z ∈ SmoothTrace.Interval) :
    ∃ a : Grid → V (2*n+1), a (0,0,μ) = 0 ∧ AnalyticAt ℝ a (0,0,μ) ∧
      (∀ᶠ p in 𝓝 ((0:Edges),(0:ℝ),μ), a p + grad (score p.1 L) (a p) +
        (2:ℝ) • project _ ((-p.2.1) • cfc (SmoothTrace.G p.2.2 β)
          (SmoothTrace.anchor z (a p))) = 0) ∧
      (∀ᶠ q in 𝓝 ((0:Edges),μ), a (q.1,0,q.2) = a (q.1,0,μ)) := by
  obtain ⟨a,h0,ha,he,hu⟩ := h.branch hm hb hz
  refine ⟨a,h0,ha,he,?_⟩
  have ht : Tendsto (fun q : Edges × ℝ => (q.1,(0:ℝ),q.2))
      (𝓝 (0,μ)) (𝓝 (0,0,μ)) :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto _
  have ht' : Tendsto (fun q : Edges × ℝ => (q.1,(0:ℝ),μ))
      (𝓝 (0,μ)) (𝓝 (0,0,μ)) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  have hta : Tendsto a (𝓝 (0,0,μ)) (𝓝 0) := h0 ▸ ha.continuousAt.tendsto
  filter_upwards [ht.eventually he,(ht'.prodMk_nhds (hta.comp ht)).eventually hu] with q hq hr
  apply hr
  simpa only [equation,neg_zero,zero_smul,map_zero,smul_zero,add_zero,Function.comp_apply]
    using! hq

end SynchronousBinary.Tsirelson.Response.Phys
