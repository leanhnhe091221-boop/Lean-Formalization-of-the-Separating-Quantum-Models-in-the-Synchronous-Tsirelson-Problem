import SynchronousBinary.Tsirelson.ThresholdPhaseFrequent
import SynchronousBinary.Tsirelson.BandAnalyticEigen
import SynchronousBinary.Tsirelson.ResponseMoving
import SynchronousBinary.Tsirelson.ContrastAnchor

/-! §12.2. Phase selection on the analytic physical branch. The parameter
μ can be chosen in any prescribed neighborhood of 1/2, then κ and δ can
be restricted independently to arbitrarily small right neighborhoods. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {r : Fin 4 → ℝ} {ε β z : ℝ}

/-- The off-diagonal perturbation of the coefficient matrix in (11.7).
The diagonal entries have no effect on the score in these coordinates. -/
def phaseGrid (α : ℝ) (r : Fin 4 → ℝ) (ε β μ κ δ : ℝ) : Grid :=
  (fun i j => Threshold.coeff α r κ β (Threshold.scale r ε) δ i j - 1,κ,μ)

lemma phaseGrid_zero (α : ℝ) (hr : ∀ i, 0 < r i) (he : 0 < ε) (β μ κ : ℝ) :
    phaseGrid α r ε β μ κ 0 = (ε • perturbation α r ε,κ,μ) := by
  refine Prod.ext ?_ rfl
  funext i j
  change Threshold.coeff α r κ β (Threshold.scale r ε) 0 i j - 1 =
    ε * perturbation α r ε i j
  rw [perturbation_coeff α hr κ β he,add_sub_cancel_left]

lemma phaseGrid_symm (α : ℝ) (r : Fin 4 → ℝ) (ε β μ κ δ : ℝ) (i j : Fin 4) :
    (phaseGrid α r ε β μ κ δ).1 i j = (phaseGrid α r ε β μ κ δ).1 j i := by
  simp only [phaseGrid, Threshold.coeff,Threshold.interaction]
  ring

lemma phaseGrid_analytic {α : ℝ} (μ κ : ℝ)
    (hc : ∀ i j, AnalyticAt ℝ
      (fun δ => Threshold.coeff α r κ β (Threshold.scale r ε) δ i j) 0) :
    AnalyticAt ℝ (phaseGrid α r ε β μ κ) 0 := by
  unfold phaseGrid
  apply AnalyticAt.prod _ analyticAt_const
  exact AnalyticAt.pi fun i => AnalyticAt.pi fun j => (hc i j).sub analyticAt_const

lemma phaseGrid_analytic_base (α : ℝ) (hr : ∀ i, 0 < r i) (he : 0 < ε) (β μ : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => phaseGrid α r ε β p.1 p.2 0) (μ,0) := by
  simp only [phaseGrid_zero α hr he]
  exact analyticAt_const.prod (analyticAt_snd.prod analyticAt_fst)

lemma phaseGrid_near (α : ℝ) (hr : ∀ i, 0 < r i) (he : 0 < ε) (β μ : ℝ)
    (hc : ∀ κ : ℝ, 0 < κ → ∀ i j, AnalyticAt ℝ
      (fun δ => Threshold.coeff α r κ β (Threshold.scale r ε) δ i j) 0)
    {P : Grid → Prop} (hp : ∀ᶠ p in 𝓝 (ε • perturbation α r ε,(0:ℝ),μ), P p) :
    ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ δ in 𝓝[>] (0:ℝ), P (phaseGrid α r ε β μ κ δ) := by
  have ht : Tendsto (fun κ => (ε • perturbation α r ε, κ, μ)) (𝓝[>] (0:ℝ))
      (𝓝 (ε • perturbation α r ε,0,μ)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds <|
      tendsto_id.prodMk_nhds tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin,ht.eventually hp.eventually_nhds] with κ hk hκ
  have h := (phaseGrid_analytic μ κ (hc κ hk)).continuousAt.tendsto
  rw [phaseGrid_zero α hr he] at h
  exact (h.eventually hκ).filter_mono nhdsWithin_le_nhds


theorem moving_phase (α : ℝ) (hr : ∀ i, 0 < r i) (he : 0 < ε)
    (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) (hz : 2 < z)
    (hc : ∀ κ : ℝ, 0 < κ → ∀ i j, AnalyticAt ℝ
      (fun δ => Threshold.coeff α r κ β (Threshold.scale r ε) δ i j) 0)
    (a : Grid → V d) (x : V d)
    (ha : ∀ᶠ μ in 𝓝 (1/2:ℝ),
      AnalyticAt ℝ a (ε • perturbation α r ε,0,μ) ∧ a (ε • perturbation α r ε,0,μ) = x)
    (e : Mat d → Fin d → ℝ) (han : AnalyticAt ℝ e (SmoothTrace.anchor z x))
    (hx : ∀ i, e (SmoothTrace.anchor z x) i ≤ 4)
    (hi : Function.Injective (e (SmoothTrace.anchor z x))) (ρ : Fin d → ℝ)
    (P : ℝ → Prop) (hp : ∀ᶠ μ in 𝓝 (1/2:ℝ), P μ) :
    ∃ μ ∈ Set.Icc (0:ℝ) 1, P μ ∧
      ∃ᶠ κ in 𝓝[>] (0:ℝ), ∃ᶠ δ in 𝓝[>] (0:ℝ),
        Threshold.PhaseClose z μ β κ δ
          (e (SmoothTrace.anchor z (a (phaseGrid α r ε β μ κ δ)))) ρ := by
  let f := fun p : Grid => e (SmoothTrace.anchor z (a p))
  apply Threshold.phase_frequently hb hz _ ρ hx hi
    (fun μ κ δ => f (phaseGrid α r ε β μ κ δ)) P
  filter_upwards [ha,hp] with μ hm hP
  let q : Grid := (ε • perturbation α r ε,0,μ)
  have hx' : a q = x := hm.2
  have h₁ : AnalyticAt ℝ (fun p => SmoothTrace.anchor z (a p)) q :=
    AnalyticAt.comp (f := fun p => ((0:ℝ),a p)) (g := fun p : ℝ × V d => SmoothTrace.anchor z p.2)
      (SmoothTrace.anchor_analytic z ((0:ℝ),a q)) (analyticAt_const.prod hm.1)
  have hf : AnalyticAt ℝ f q :=
    AnalyticAt.comp (f := fun p => SmoothTrace.anchor z (a p)) (g := e)
      (by rw [hx']; exact han) h₁
  have hf' (i : Fin d) : AnalyticAt ℝ (fun p => f p i) q :=
    ((ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).analyticAt _).comp hf
  refine ⟨hP,?_,?_,?_⟩
  · intro i
    rw [phaseGrid_zero α hr he]
    exact congrArg (fun a => e (SmoothTrace.anchor z a) i) hx'
  · intro i
    apply AnalyticAt.comp (g := fun p => f p i)
      (f := fun p : ℝ × ℝ => phaseGrid α r ε β p.1 p.2 0) _ (phaseGrid_analytic_base α hr he β μ)
    rw [phaseGrid_zero α hr he]
    exact hf' i
  · have ht : Tendsto (fun κ => (ε • perturbation α r ε, κ, μ)) (𝓝[>] (0:ℝ)) (𝓝 q) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds <|
        tendsto_id.prodMk_nhds tendsto_const_nhds)
    apply eventually_all.mpr
    intro i
    filter_upwards [self_mem_nhdsWithin, ht.eventually (hf' i).eventually_analyticAt]
      with κ hk hκ
    apply AnalyticAt.differentiableAt
    apply AnalyticAt.comp (g := fun p => f p i) _ (phaseGrid_analytic μ κ (hc κ hk))
    rw [phaseGrid_zero α hr he]
    exact hκ


/-- Analyticity and constancy of the base point along the family for
every sufficiently small physical interaction. -/
theorem phase_base_near (α : ℝ) (hr : r 0 ≠ r 1) (a : Grid → V d)
    (ha : AnalyticAt ℝ a (0,0,1/2))
    (he : ∀ᶠ q in 𝓝 ((0:Edges),(1/2:ℝ)), a (q.1,0,q.2) = a (q.1,0,1/2)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ μ in 𝓝 (1/2:ℝ),
      AnalyticAt ℝ a (ε • perturbation α r ε,0,μ) ∧
        a (ε • perturbation α r ε,0,μ) = a (ε • perturbation α r ε,0,1/2) := by
  have he₀ : Tendsto (fun ε : ℝ => ε • perturbation α r ε)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using! (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).smul (perturbation_continuous α hr).tendsto
  have hg : Tendsto (fun q : Edges × ℝ => (q.1,(0:ℝ),q.2))
      (𝓝 (0,1/2)) (𝓝 (0,0,1/2)) :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto _
  have hh := (hg.eventually ha.eventually_analyticAt).and he
  filter_upwards [(he₀.prodMk_nhds (y := (1/2:ℝ)) tendsto_const_nhds).eventually
    hh.eventually_nhds] with ε hε
  have hq : Tendsto (fun μ : ℝ => (ε • perturbation α r ε,μ))
      (𝓝 (1/2:ℝ)) (𝓝 (ε • perturbation α r ε,1/2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hq.eventually hε

end SynchronousBinary.Tsirelson.Response.Phys
