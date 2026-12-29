import SynchronousBinary.Tsirelson.ContrastEstimate
import SynchronousBinary.Tsirelson.EmbeddingTrials
import SynchronousBinary.Tsirelson.ResponseTrialTest

/-! Matching the phase grid, the physical spectral coordinates and the
two estimates, with their common normalization. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Phys
open Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n d : ℕ} {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

theorem Section.projection_near (h : Section n L) :
    ∀ᶠ x in 𝓝 (0 : V (2*n+1)), (∀ i, IsStarProjection (projection L x i)) ∧
      ∑ i, projection L x i = SmoothTrace.anchor (level n) x := by
  filter_upwards [h.he] with x hx
  refine ⟨fun i => GlobalCritical.physical_proj _ (hx.1 i).1 (hx.1 i).2,?_⟩
  rw [projection_sum hx.2,SmoothTrace.anchor,bPhys,level]
  rw [show (4:ℝ)/Rigid.size n/2 = 2/Rigid.size n by ring]

theorem curved_gradient_small {μ β κ δ U : ℝ}
    (α : ℝ) (r : Fin 4 → ℝ) (ε : ℝ)
    (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc 0 (1/32:ℝ))
    (hk : 0 < κ) (hk' : κ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ κ^2)
    (hz : level n = κ*U + 1/2) (x : ℝ) (hx : x ∈ SmoothTrace.Interval) :
    |(curvedData (level n) α r ε κ β U μ δ).g x| ≤ 27*κ := by
  apply (SmoothTrace.gradient_bound_scalar hm hb κ _ hx).trans
  rw [abs_of_pos hk]
  linarith only [GlobalCritical.grid_linear_bound hm hb hk hk' hd hd' hz]

abbrev OrthoPoint (d : ℕ) := {q : TestPoint d // OrthoRows q.2}

/-- The small-scale consequence of the physical test. All amplifications
use the same Hessian, the same projection anchor and the same error. -/
def LocalTrials : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ L, Section n L →
    ∀ᶠ p in 𝓝 ((0:Edges),(0:V (2*n+1))),
    (∀ i j, p.1 i j = p.1 j i) → p.2 + grad (score p.1 L) p.2 = 0 →
    ∀ (w : Family (2*n+1)) (_hw : OrthoRows w) (s : Fin (2*n+1) → ℝ),
    (∀ i, Eig (SmoothTrace.anchor (level n) p.2) (s i) (w i)) →
    ∀ (M η : ℝ), 0 < η →
    ∃ C b : ℝ, 1 ≤ C ∧ M ≤ C ∧ 0 < b ∧
    ∀ᶠ q : TestPoint (2*n+1) in 𝓝 (p,w), ∀ hv : OrthoRows q.2,
    ∀ (α : ℝ) (r : Fin 4 → ℝ) (ε μ β U κ δ : ℝ),
      0 < κ → κ < b → 0 < δ → δ < κ^2 →
      (phaseGrid α r ε β μ κ δ).1 = q.1.1 →
      Lift.Trials (1 + hess (score q.1.1 L) q.1.2) (eigVec q.2 hv)
        (curvedData (level n) α r ε κ β U μ δ) (projection L q.1.2) C (κ*δ) η (27*κ)

end SynchronousBinary.Tsirelson.Response.Phys
