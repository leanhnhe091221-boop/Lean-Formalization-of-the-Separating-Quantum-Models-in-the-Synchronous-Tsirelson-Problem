import SynchronousBinary.Tsirelson.ContrastEigen
import SynchronousBinary.Tsirelson.ResponseAnchor

/-! The coefficient curve from §11.3 and the corresponding sequence of
critical points for §12.1. All limits are taken with positive ε. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Band Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- The coefficient of ε in the fixed-anchor interaction. -/
def perturbation (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ) : Edges :=
  let u := Threshold.sites α r 0 0 (Threshold.scale r ε) 0
  fun i j => Threshold.interaction α (r 0 + r 1) (u i) (u j)

theorem perturbation_coeff (α : ℝ) {r : Fin 4 → ℝ} (hp : ∀ i, 0 < r i)
    (κ β : ℝ) {ε : ℝ} (he : 0 < ε) (i j : Fin 4) :
    Threshold.coeff α r κ β (Threshold.scale r ε) 0 i j =
      1 + ε * perturbation α r ε i j := by
  rw [Threshold.coeff_fixed α r κ β 0 0,Threshold.coeff,Threshold.scale_squared hp he]
  rfl

theorem perturbation_zero (α : ℝ) {r : Fin 4 → ℝ} (hr : r 0 ≠ r 1) (i j : Fin 4) :
    perturbation α r 0 i j = Threshold.interaction α (r 0 + r 1) (r i) (r j) := by
  simp [perturbation,Threshold.scale,Threshold.sites_origin α hr]

theorem perturbation_continuous (α : ℝ) {r : Fin 4 → ℝ} (hr : r 0 ≠ r 1) :
    ContinuousAt (perturbation α r) 0 := by
  have hs : ContinuousAt (Threshold.scale r) 0 := by unfold Threshold.scale; fun_prop
  have hu (i) : ContinuousAt
      (fun ε => Threshold.sites α r 0 0 (Threshold.scale r ε) 0 i) 0 := by
    apply ContinuousAt.comp (g := fun s => Threshold.sites α r 0 0 s 0 i)
      (f := Threshold.scale r) _ hs
    simpa [Threshold.scale] using (Threshold.sites_analytic_scale α hr 0 0 i).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  exact ((hu i).mul (hu j)).mul (continuousAt_const.add
    (((hu i).sub continuousAt_const).mul ((hu j).sub continuousAt_const)))

variable {n : ℕ} {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.anchor_sequence (h : Section n L) (α : ℝ) {r : Fin 4 → ℝ}
    (hr : r 0 ≠ r 1) :
    ∃ (ε : ℕ → ℝ) (a : ℕ → V (2*n+1)),
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ k, a k = -(ε k • grad (score (perturbation α r (ε k)) L) (a k)) := by
  let c := perturbation α r
  obtain ⟨x,h₀,hx,hstat⟩ := joint_anchor (fun z => score z L) (c 0) (h.joint_score (c 0))
  have ht : Tendsto (fun ε : ℝ => (ε,c ε)) (𝓝 0) (𝓝 (0,c 0)) :=
    tendsto_id.prodMk_nhds (perturbation_continuous α hr).tendsto
  obtain ⟨ε,hε⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨he,hp⟩ := tendsto_nhdsWithin_iff.mp hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hp.and ((ht.comp he).eventually hstat))
  let e := fun k => ε (k+N)
  have he' : Tendsto e atTop (𝓝 0) := he.comp (tendsto_add_atTop_nat N)
  refine ⟨e,fun k => x (e k,c (e k)),fun k => (hN _ (Nat.le_add_left N k)).1,he',?_,
    fun k => (hN _ (Nat.le_add_left N k)).2⟩
  rw [← h₀]
  exact (hx.continuousAt.tendsto.comp ht).comp he'

end SynchronousBinary.Tsirelson.Response.Phys

