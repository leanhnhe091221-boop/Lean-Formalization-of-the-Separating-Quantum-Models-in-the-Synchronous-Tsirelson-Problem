import SynchronousBinary.Tsirelson.GlobalCriticalBridge
import SynchronousBinary.Tsirelson.SmoothTraceAnchor
import SynchronousBinary.Tsirelson.ResponseCritical

/-! A single neighborhood of the physical section works for all
small coefficients and every permitted amplification. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower

open SmoothTrace Response.Phys Filter Topology
open scoped Matrix.Norms.Frobenius
variable {n : ℕ} {L : Fin 4 → V (2*n+1) → Mat n}

lemma displacement_small (h : Section n L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : V (2*n+1)), shiftSize (displacement (projection L x)) ≤ ε := by
  let f (x : V (2*n+1)) := shiftSize (displacement (projection L x))
  have hc (i : Fin 4) : ContinuousAt (L i) 0 := (h.ha i).continuousAt
  have hf : ContinuousAt f 0 := by
    unfold f shiftSize displacement mass physical projection
    fun_prop
  have hz : f 0 = 0 := by
    simp [f,shiftSize,displacement,mass,projection,physical,h.h0]
  exact (hf.tendsto.eventually (gt_mem_nhds (show f 0 < ε by rwa [hz]))).mono fun _ hx => le_of_lt hx

theorem section_stability (h : Section n L) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ∀ D : Data,
        D.z = 2+2/size n → D.Regular ε → (∀ i, |D.b i| ≤ ε) →
        (∀ t ∈ Interval, |D.g t| ≤ ε) →
        let R := projection L x
        (∀ i, Commute (D.physicalGrad R i) (R i)) → Stable n D R c := by
  obtain ⟨ε,c,hε,hc,H⟩ := physical_stability n
  refine ⟨ε,c,hε,hc,?_⟩
  filter_upwards [h.he,displacement_small h hε] with x hx hy
  intro D hz hD hb hg R he
  exact H D hz hD hb hg R hy (fun i => physical_proj _ (hx.1 i).1 (hx.1 i).2) he

def smooth (n : ℕ) (b : Fin 4 → ℝ) (C : Moments (Fin 4)) (κ μ β a : ℝ) : Data :=
  ⟨2+2/size n,b,C,perturbation κ μ β a,gradient κ μ β a⟩

lemma smooth_regular (n : ℕ) (b : Fin 4 → ℝ) {C : Moments (Fin 4)} {κ μ β a ε : ℝ}
    (hs : ∀ i j, C i j = C j i) (hC : ∀ i j, |C i j| ≤ ε)
    (hm : μ ∈ Set.Icc 0 1) (hb : β ∈ Set.Ioc 0 (1/32:ℝ))
    (hk : 6*|κ| + |a| ≤ ε) :
    (smooth n b C κ μ β a).Regular ε where
  symm := hs
  small := hC
  cf := fun _ ht => (perturbation_derivative hm hb κ a ht).continuousAt.continuousWithinAt
  cg := fun _ ht => (gradient_derivative hm hb κ a ht).continuousAt.continuousWithinAt
  remainder s hs' t ht := (gradient_scalar hm hb κ a s hs' t ht).trans
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg κ,abs_nonneg a]) (sq_nonneg _))

theorem smooth_stability (h : Section n L) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ∀ (b : Fin 4 → ℝ) (C : Moments (Fin 4)) (κ μ β a : ℝ),
        (∀ i j, C i j = C j i) → (∀ i j, |C i j| ≤ ε) → (∀ i, |b i| ≤ ε) →
        μ ∈ Set.Icc 0 1 → β ∈ Set.Ioc 0 (1/32:ℝ) → 6*|κ| + |a| ≤ ε →
        let R := projection L x
        let D := smooth n b C κ μ β a
        (∀ i, Commute (D.physicalGrad R i) (R i)) → Stable n D R c := by
  obtain ⟨ε,c,hε,hc,H⟩ := section_stability h
  refine ⟨ε,c,hε,hc,?_⟩
  filter_upwards [H] with x hx
  intro b C κ μ β a hs hC hb hm hβ hk R D he
  exact hx D rfl (smooth_regular n b hs hC hm hβ hk) hb
    (fun _ ht => (gradient_bound_scalar hm hβ κ a ht).trans hk) he

end SynchronousBinary.Tsirelson.GlobalCritical
