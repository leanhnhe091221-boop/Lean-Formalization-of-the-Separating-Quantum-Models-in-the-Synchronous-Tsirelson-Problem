import SynchronousBinary.Tsirelson.EmbeddingUniform
import SynchronousBinary.Tsirelson.GlobalCriticalScore
import SynchronousBinary.Tsirelson.SmoothTracePrimitive

/-! §§11.3 and 12.1. The smooth energy of the curved threshold experiment,
with its smallness estimates in the required order of parameters. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open SmoothTrace Threshold Filter Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

def curvedData (z α : ℝ) (r : Fin 4 → ℝ) (ε κ β U μ δ : ℝ) : GlobalCritical.Data where
  z := z
  b := 0
  c := fun i j => if i = j then 0 else coeff α r κ β (scale r ε) δ i j - 1
  f := perturbation κ μ β (κ*δ*(curve U μ β 0 - 1/2))
  g := gradient κ μ β (κ*δ*(curve U μ β 0 - 1/2))

def curvedConstant (z κ β U μ δ : ℝ) : ℝ :=
  -κ * (-U*μ + U^2/2 + β*U^3/3 + core μ β 0 + δ/2*curve U μ β 0 +
    δ^2/12*slope U β 0) - z^2/2

theorem curved_coeff_symm (α : ℝ) (r : Fin 4 → ℝ) (κ β s δ : ℝ) (i j : Fin 4) :
    coeff α r κ β s δ i j = coeff α r κ β s δ j i := by
  unfold coeff interaction
  ring

theorem curved_remainder (z α : ℝ) (r : Fin 4 → ℝ) (ε κ U δ : ℝ)
    {μ β : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32)) :
    let D := curvedData z α r ε κ β U μ δ
    ∀ s ∈ Interval, ∀ t ∈ Interval, |D.f t - D.f s - D.g s * (t-s)| ≤ (2*|κ|)*(t-s)^2 :=
  gradient_scalar hm hb κ _

theorem curved_coeff_small (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i)
    (hr : r 0 ≠ r 1) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ κ β : ℝ, ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i j,
      |coeff α r κ β (scale r ε) δ i j - 1| < σ := by
  have ha (i j : Fin 4) :
      ∀ᶠ s in 𝓝 (0:ℝ), |coeff α r 0 0 s 0 i j - 1| < σ := by
    have hi := (sites_analytic_scale α hr 0 0 i).continuousAt
    have hj := (sites_analytic_scale α hr 0 0 j).continuousAt
    have hc : ContinuousAt (fun s => |coeff α r 0 0 s 0 i j - 1|) 0 := by
      unfold coeff interaction
      fun_prop
    refine hc.eventually (gt_mem_nhds ?_)
    simp [coeff,hσ]
  have hs := (tendsto_nhdsWithin_iff.mp (scale_tendsto hp)).1.eventually
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ha i j)
  filter_upwards [hs,(scale_tendsto hp).eventually (uniform_coefficients α hp hr)]
    with ε he hunif
  intro κ β
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hc : ContinuousAt (fun δ => |coeff α r κ β (scale r ε) δ i j - 1|) 0 :=
    (((hunif κ β).1 i j).continuousAt.sub continuousAt_const).abs
  refine hc.eventually (gt_mem_nhds ?_)
  dsimp only
  rw [coeff_fixed α r κ β 0 0]
  exact he i j

theorem curved_regular (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i)
    (hr : r 0 ≠ r 1) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ κ in 𝓝[>] (0:ℝ),
      ∀ {μ β U z : ℝ}, μ ∈ Set.Icc (0:ℝ) 1 → β ∈ Set.Ioc (0:ℝ) (1/32) →
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        let D := curvedData z α r ε κ β U μ δ
        D.Regular σ ∧ (∀ i, |D.b i| ≤ σ) ∧ (∀ x ∈ Interval, |D.g x| ≤ σ) := by
  filter_upwards [curved_coeff_small α hp hr hσ] with ε he
  have hk : ∀ᶠ κ in 𝓝[>] (0:ℝ), 6*|κ| < σ := by
    have h : ContinuousAt (fun κ : ℝ => 6*|κ|) 0 := by fun_prop
    exact (h.eventually (gt_mem_nhds (by simpa using hσ))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hk] with κ hk'
  intro μ β U z hm hb
  have hlin : ∀ᶠ δ in 𝓝 (0:ℝ), 6*|κ|+|κ*δ*(curve U μ β 0 - 1/2)| < σ := by
    have h : ContinuousAt (fun δ => 6*|κ|+|κ*δ*(curve U μ β 0 - 1/2)|) 0 := by fun_prop
    exact h.eventually (gt_mem_nhds (by simpa using hk'))
  filter_upwards [(he κ β).filter_mono nhdsWithin_le_nhds,
    hlin.filter_mono nhdsWithin_le_nhds] with δ hc hl
  refine ⟨⟨?_,?_,?_,?_,?_⟩,fun i => by simpa [curvedData] using hσ.le,
    fun x hx => (gradient_bound_scalar hm hb _ _ hx).trans hl.le⟩
  · intro i j
    simp only [curvedData,eq_comm (a:=j) (b:=i),curved_coeff_symm α r κ β _ δ j i]
  · intro i j
    simp only [curvedData]
    split
    · simpa using hσ.le
    exact (hc i j).le
  · exact fun x hx => (perturbation_derivative hm hb _ _ hx).continuousAt.continuousWithinAt
  · exact fun x hx => (gradient_derivative hm hb _ _ hx).continuousAt.continuousWithinAt
  · intro s hs t ht
    exact (gradient_scalar hm hb _ _ s hs t ht).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg κ]) (sq_nonneg _))

end SynchronousBinary.Tsirelson.Response
