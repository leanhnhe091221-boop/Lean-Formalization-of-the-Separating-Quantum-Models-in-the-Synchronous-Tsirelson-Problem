import SynchronousBinary.Tsirelson.ResponseLiftCorner
import SynchronousBinary.Tsirelson.EmbeddingTracialWave

/-! §12.3. The tracial variational comparison with an actual clipped-wave
trace increment. The corner error is uniform in the auxiliary size. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid.LinearRepair Blocks Threshold
open Phys (V response amp riesz bilinearLift)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
variable {d : ℕ} {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem upper_from_wave (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ)
    (p : B ≃⋆ₐ[ℂ] Matrix (Fin d) (Fin d) A)
    (hdec : ∀ x, (d:ℝ) * (τ x).re = ∑ i, (θ (p x i i)).re)
    (hθ : θ 1 = 1) (cyθ : ∀ x y, θ (x*y) = θ (y*x))
    (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)
    (hd : 0 < d) (T : V d →L[ℝ] V d)
    (g : Fin d → V d) (l : Fin d → ℝ) (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))
    (s : Fin d → ℝ) (hi : Function.Injective s)
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 4) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ i j, i ≠ j → |(s i - s j)⁻¹| ≤ L)
    {U μ β κ δ η : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ i, ∃ n : ℤ, |invCurve U μ β (s i) / δ - n - κ / rad μ β (s i) * (-l) i| ≤ κ*η)
    (H X : B) (he : p H = Matrix.diagonal (fun i => s i • (1 : A)))
    (hx : IsSelfAdjoint X) {V : ℝ} (hv : ‖τ.toPreGNS X‖ ≤ V)
    (hl : 0 ≤ H + (κ*δ) • X)
    (hu : H + (κ*δ) • X ≤ (4 : ℝ) • (1 : B))
    (smooth cost e r err : ℝ)
    (hr : pair θ (center Q) (fun i => read (g i).val (amp (riesz T g) (center Q))) ≤
      pair θ (center Q) (fun i => p X i i) + r)
    (hsm : smooth ≤ bilinearLift T θ (amp (riesz T g) (center Q)) (amp (riesz T g) (center Q)) / 2 + e)
    (hc : let f := clippedWave U μ β κ δ
          cost + e + (totalError (-l) L V κ δ η + r) ≤
            smooth + (d:ℝ) * (τ (cfc f (H + (κ*δ) • X)) - τ (cfc f H)).re / (κ*δ)^2 + err) :
    UpperEstimate T g θ Q l cost err := by
  refine upper_from_corner T g l θ cyθ Q hq (fun i => p X i i) (diag_sa p hx)
    smooth _ cost e (totalError (-l) L V κ δ η) r err ?_ hr hsm hc
  have hu' (i : Fin d) : CFC.abs (p X i i + (-l) i • (1:A)) =
      cfc (fun x : ℝ => |x|) (p X i i + (-l) i • (1:A)) := by
    have hsa : IsSelfAdjoint (p X i i + (-l) i • (1:A)) :=
      (diag_sa p hx i).add ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one A))
    simpa only [Real.norm_eq_abs] using CFC.abs_eq_cfc_norm _ hsa
  simp only [hu']
  exact Blocks.tracial_corner θ τ p hdec hθ cyc hτ hd s (-l) hi hs hL hg hm hb hk hδ hp H X he hx hv hl hu

end SynchronousBinary.Tsirelson.Response.Lift
