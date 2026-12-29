import SynchronousBinary.Tsirelson.GlobalCriticalMovingBranch
import SynchronousBinary.Tsirelson.ContrastBounds

/-! Uniform stability along the analytic physical branch, including
the unbiased endpoint of the perturbation. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower

open SmoothTrace Response.Phys Filter Topology
open scoped Matrix.Norms.Frobenius
variable {n : ℕ} {L : Fin 4 → V (2*n+1) → Mat n} {μ β : ℝ}

def Controlled (n : ℕ) (D : Data) (R : Fin 4 → Mat n) (γ : ℝ) : Prop :=
  ∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (F : Site n → Site n → B) (hF : Rigid.MatrixUnits F),
      D.Control (fun i => ampHom hF (R i)) γ

def OnBranch (n : ℕ) (L : Fin 4 → V (2*n+1) → Mat n) (β ε c : ℝ)
    (x : V (2*n+1)) (p : Grid) : Prop :=
  (∀ i j, p.1 i j = p.1 j i) → p.2.2 ∈ Set.Icc 0 1 →
  ∀ (b : Fin 4 → ℝ) (a : ℝ), (∀ i, |b i| ≤ ε) → |a| ≤ ε →
    let D := smooth n b p.1 p.2.1 p.2.2 β a
    let R := projection L x
    Stable n D R c ∧ Controlled n D R (2 * |p.2.1|)

lemma uniform_control (h : Section n L) :
    ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ∀ (b : Fin 4 → ℝ) (C : Moments (Fin 4)) (κ μ β a : ℝ),
      (∀ i j, C i j = C j i) → (∀ i j, |C i j| ≤ 1/7) → (∀ i, |b i| ≤ 1/7) →
      μ ∈ Set.Icc 0 1 → β ∈ Set.Ioc 0 (1/32:ℝ) → 6*|κ| + |a| ≤ 1/7 →
      equation L (2+2/size n) β ((C,κ,μ),x) = 0 →
      Controlled n (smooth n b C κ μ β a) (projection L x) (2*|κ|) := by
  filter_upwards [solved_commute h,h.he,displacement_small h (by norm_num : (0:ℝ) < 1/7)]
    with x he hx hy
  intro b C κ μ β a hs hC hb hm hβ hk hsol B _ _ _ F hf
  let R := projection L x
  have hr (i) : IsStarProjection (R i) := physical_proj _ (hx.1 i).1 (hx.1 i).2
  have hp : Projections (fun i => ampHom hf (R i)) := fun i => (hr i).map _
  have hD := smooth_regular n b hs hC hm hβ hk
  let D := smooth n b C κ μ β a
  refine ⟨hp,?_,hs,fun i j => (hC i j).trans (by norm_num),?_,hD.cf,hD.cg,by positivity,
    gradient_scalar hm hβ κ a⟩
  · intro i
    rw [←amp_grad hf D R hr i]
    exact (he b C κ μ β a hs hsol i).map _
  · intro i
    rcases subsingleton_or_nontrivial B with hB | hB
    · rw [Subsingleton.elim (D.grad _ i) 0,norm_zero]
      norm_num
    have hp' : Projections (shifted F (displacement R)) := by rwa [shifted_eq hf]
    have hq := D.grad_norm hf rfl hD hb
      (fun _ ht => (gradient_bound_scalar hm hβ κ a ht).trans hk) hy hp' i
    rw [shifted_eq hf] at hq
    exact hq.trans (by norm_num)

lemma stability_on_branch (h : Section n L) (hb : β ∈ Set.Ioc 0 (1/32:ℝ))
    {r : Grid → V (2*n+1)} (hr : Tendsto r (𝓝 (0,0,μ)) (𝓝 0))
    (he : ∀ᶠ p in 𝓝 (0,0,μ), equation L (2+2/size n) β (p,r p) = 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ᶠ p in 𝓝 (0,0,μ), OnBranch n L β ε c (r p) p := by
  obtain ⟨u,c,hu,hc,H⟩ := solved_stability h
  let ε := min u (1/7)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε/2,c,by positivity,hc,?_⟩
  have hC : ∀ᶠ p : Grid in 𝓝 (0,0,μ), ∀ i j, |p.1 i j| ≤ ε := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h' : Continuous (fun p : Grid => |p.1 i j|) := by fun_prop
    exact (h'.continuousAt.eventually (gt_mem_nhds (by simpa using hε))).mono
      fun _ ht => le_of_lt ht
  have hk : ∀ᶠ p : Grid in 𝓝 (0,0,μ), 6*|p.2.1| ≤ ε/2 := by
    have h' : Continuous (fun p : Grid => 6*|p.2.1|) := by fun_prop
    exact (h'.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hε))).mono
      fun _ ht => le_of_lt ht
  filter_upwards [he,hC,hk,hr.eventually H,hr.eventually (uniform_control h)]
    with p hep hCp hkp hs hc'
  intro hsym hm b a hB ha
  have hk' : 6*|p.2.1| + |a| ≤ ε := by linarith
  have hB' (i) : |b i| ≤ ε := by linarith [hB i]
  exact ⟨hs b p.1 _ _ _ a hsym (fun i j => (hCp i j).trans (min_le_left _ _))
    (fun i => (hB' i).trans (min_le_left _ _)) hm hb (hk'.trans (min_le_left _ _)) hep,
    hc' b p.1 _ _ _ a hsym (fun i j => (hCp i j).trans (min_le_right _ _))
      (fun i => (hB' i).trans (min_le_right _ _)) hm hb (hk'.trans (min_le_right _ _)) hep⟩

lemma anchor_interval (n : ℕ) : 2+2/size n ∈ Interval := by
  have hi : 1 ≤ size n := by
    unfold size
    exact_mod_cast (show 1 ≤ 2*n+1 by omega)
  have hp := size_pos n
  exact ⟨by positivity,by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 2) hi]⟩

/-- The analytic branch of the perturbed physical point simultaneously
provides global quadratic growth and a second-order control estimate. -/
theorem moving_stability (h : Section n L) (hm : μ ∈ Set.Icc 0 1)
    (hb : β ∈ Set.Ioc 0 (1/32:ℝ)) :
    ∃ (r : Grid → V (2*n+1)) (ε c : ℝ), 0 < ε ∧ 0 < c ∧
      r (0,0,μ) = 0 ∧ AnalyticAt ℝ r (0,0,μ) ∧
      (∀ᶠ p in 𝓝 (0,0,μ), equation L (2+2/size n) β (p,r p) = 0) ∧
      (∀ᶠ q in 𝓝 (0,μ), r (q.1,0,q.2) = r (q.1,0,μ)) ∧
      ∀ᶠ p in 𝓝 (0,0,μ), OnBranch n L β ε c (r p) p := by
  obtain ⟨r,h0,ha,he,hu⟩ := h.moving_anchor hm hb (anchor_interval n)
  have hr : Tendsto r (𝓝 (0,0,μ)) (𝓝 0) := h0 ▸ ha.continuousAt.tendsto
  obtain ⟨ε,c,hε,hc,H⟩ := stability_on_branch h hb hr he
  exact ⟨r,ε,c,hε,hc,h0,ha,he,hu,H⟩

end SynchronousBinary.Tsirelson.GlobalCritical
