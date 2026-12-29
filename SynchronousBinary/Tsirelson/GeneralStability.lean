import SynchronousBinary.Tsirelson.GeneralBranch
import SynchronousBinary.Tsirelson.GlobalCriticalUnique

/-! Lemma 12.2 in bounded Taylor coordinates. The uniform coercivity
and uniqueness radii are fixed before choosing a perturbation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.GlobalCritical.General
open Filter Topology Response.Phys Rigid Rigid.LinearRepair MatrixAnalysis
open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {n : ℕ}

open scoped Matrix.Norms.L2Operator in
def UniqueNear (n : ℕ) (D : Data) (R : Fin 4 → Mat n) (ρ : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d] (F : Site n → Site n → CMatrix d) (hF : Rigid.MatrixUnits F)
      (P : Fin 4 → CMatrix d), Projections P → (∀ i, ‖P i - anchor F i‖ ≤ ρ) →
      (∀ i, Commute (D.grad P i) (P i)) →
      ∃ u : unitary (CMatrix d), P = rotate u (fun i => ampHom hF (R i))

structure Minimum (n : ℕ) (D : Data) (R : Fin 4 → Mat n) (c ρ : ℝ) : Prop where
  proj : ∀ i, IsStarProjection (R i)
  critical : ∀ i, Commute (D.physicalGrad R i) (R i)
  unique : UniqueNear n D R ρ
  stable : Stable n D R c

lemma uniform_minimum (n : ℕ) :
    ∃ ε c ρ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < ρ ∧
    ∀ D : Data, D.z = level n → D.Regular ε → (∀ i, |D.b i| ≤ ε) →
      (∀ t ∈ SmoothTrace.Interval, |D.g t| ≤ ε) →
      ∀ R : Fin 4 → Mat n, shiftSize (displacement R) ≤ ε →
      (∀ i, IsStarProjection (R i)) → (∀ i, Commute (D.physicalGrad R i) (R i)) →
      Minimum n D R c ρ := by
  obtain ⟨ε,c,he,hc,h⟩ := physical_stability n
  obtain ⟨u,hu,g⟩ := local_unique n
  refine ⟨min ε u,c,u/4,lt_min he hu,hc,by positivity,?_⟩
  intro D hz hd hb hg R hr hp hcom
  have hε : min ε u ≤ ε := min_le_left _ _
  have hᵤ : min ε u ≤ u := min_le_right _ _
  exact ⟨hp,hcom,
    g D hz (hd.mono hᵤ) (fun i => (hb i).trans hᵤ)
      (fun t ht => (hg t ht).trans hᵤ) R (hr.trans hᵤ) hp hcom,
    h D hz (hd.mono hε) (fun i => (hb i).trans hε)
      (fun t ht => (hg t ht).trans hε) R (hr.trans hε) hp hcom⟩

open scoped Matrix.Norms.Frobenius

theorem coefficient_solution (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (R : Input → Fin 4 → Mat n) (ε c ρ K : ℝ),
      0 < ε ∧ 0 < c ∧ 0 < ρ ∧ 0 ≤ K ∧
      (∀ i, R 0 i = physical (Band.sPhys n i)) ∧
      ∀ p : Input, ‖p‖ ≤ ε →
        (∀ i, AnalyticAt ℝ (fun q => R q i) p) ∧
        (∀ i, ‖R p i - physical (Band.sPhys n i)‖ ≤ K*‖p‖) ∧
        ∀ D : Data, D.z = level n → D.Regular ε → (∀ i, |D.b i| ≤ ε) →
          (∀ t ∈ SmoothTrace.Interval, |D.g t| ≤ ε) →
          D.c = p.1 → Models r (level n) p.2 D.g → Minimum n D (R p) c ρ := by
  obtain ⟨L,hL⟩ := Section.nonempty n
  obtain ⟨ε,c,ρ,hε,hc,hρ,hmin⟩ := uniform_minimum n
  obtain ⟨a,h0,ha,hs,_⟩ := branch hL r
  obtain ⟨K,hK,hd⟩ := displacement_bound hL ha h0
  let R p := projection L (a p)
  have hl : Tendsto a (𝓝 0) (𝓝 0) := h0 ▸ ha.continuousAt.tendsto
  have han : ∀ᶠ p in 𝓝 (0:Input), ∀ i, AnalyticAt ℝ (fun q => R q i) p :=
    eventually_all.mpr fun i => (projections_analytic hL ha h0 i).eventually_analyticAt
  have near := han.and (hd.and (hs.and ((hl.eventually hL.he).and
    ((hl.eventually (displacement_small hL hε)).and (hl.eventually (stationary_commute hL hr))))))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨R,min ε (δ/2),c,ρ,K,lt_min hε (half_pos hδ),hc,hρ,hK,?_,?_⟩
  · intro i
    simp only [R,projection,physical,h0,hL.h0]
  intro p hp
  have hm : p ∈ Metric.ball (0:Input) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hp.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  obtain ⟨han',hd',hs',he',hshift,hcom⟩ := hball hm
  refine ⟨han',hd',?_⟩
  intro D hz hD hb hg hC hmodel
  have hle : min ε (δ/2) ≤ ε := min_le_left _ _
  refine hmin D hz (hD.mono hle) (fun i => (hb i).trans hle)
    (fun t ht => (hg t ht).trans hle) (R p) hshift
    (fun i => physical_proj _ (he'.1 i).1 (he'.1 i).2)
    (hcom D _ hD.symm hmodel ?_)
  rw [hC]
  exact hs'

end SynchronousBinary.Tsirelson.GlobalCritical.General
