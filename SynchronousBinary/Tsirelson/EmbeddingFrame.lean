import SynchronousBinary.Tsirelson.EmbeddingTrials
import SynchronousBinary.Tsirelson.EmbeddingAxes

/-! §12.3. Actual comparison from physical control, separated corners,
and the amplified Taylor pairings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid.LinearRepair GlobalCritical Restricted
open Phys (V response eigVec)
open Band (Family OrthoRows Eig)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
variable {n : ℕ} {z κ β U μ δ L ξ C η b c a err : ℝ}
    {s l : Fin (2*n+1) → ℝ}

/-- Use a physical test in the frame attached to arbitrary tensor coordinates. -/
theorem Trials.on_frame {H : V (2*n+1) →L[ℝ] V (2*n+1)}
    {D : GlobalCritical.Data} {R : Fin 4 → Rigid.Mat n}
    {v : Family (2*n+1)} {hv : OrthoRows v} {t : ℝ}
    (h : Trials H (eigVec v hv) D R C t η a)
    (hr : ∀ i, IsStarProjection (R i)) (he : ∀ i, Eig (∑ j, R j) (s i) (v i))
    (ha : ∀ x ∈ SmoothTrace.Interval, |D.g x| ≤ a)
    {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ) (q p : B ≃⋆ₐ[ℂ] Mat A (2*n+1))
    (hθ : θ 1 = 1) (hτ : τ 1 = 1) (cyθ : ∀ x y, θ (x*y) = θ (y*x))
    (cyτ : ∀ x y, τ (x*y) = τ (y*x))
    (hdec : ∀ Y, ((2*n+1:ℕ):ℝ)*(τ Y).re = ∑ i, (θ (q Y i i)).re)
    (hrot : ∀ Y, rotateCoordinates A v hv (q Y) = p Y) :
    p (∑ i, ampHom (frame_units q) (R i)) = Matrix.diagonal (fun i => s i • (1:A)) ∧
      ∀ Q : Rigid.Site n → A, (∀ i, IsStarProjection (Q i)) →
        TrialEstimate θ τ p H (eigVec v hv) Q D (fun i => ampHom (frame_units q) (R i)) C t η := by
  have hp : Projections (fun i => ampHom (frame_units q) (R i)) :=
    fun i => (hr i).map _
  constructor
  · rw [← hrot,← map_sum,frame_amp,rotateCoordinates_anchor v hv _ s he]
  · exact h θ τ q p hθ hτ cyθ cyτ hdec
      (fun Y i => by rw [← hrot,rotateCoordinates_diag]) _ (fun _ => frame_amp _ _) hp
      (norm_cfc_le ((abs_nonneg _).trans (ha 0 (by constructor <;> norm_num)))
        (fun x hx => by
          rw [Real.norm_eq_abs]
          exact ha x (GlobalCritical.Data.sum_spectrum hp hx)))

end SynchronousBinary.Tsirelson.Response.Lift
