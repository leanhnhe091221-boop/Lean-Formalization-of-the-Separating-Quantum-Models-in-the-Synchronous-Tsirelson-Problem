import SynchronousBinary.Tsirelson.CornerPhaseTrial
import SynchronousBinary.Tsirelson.ResponseLiftPair

/-! §12.3. A single physical test controls the trial fields in both
the original tracial amplification and the amplified finite competitors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid.LinearRepair GlobalCritical
open Phys (V)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
variable {d : ℕ}

def Trials (H : V d →L[ℝ] V d) (g : Fin d → V d) (D : GlobalCritical.Data)
    (R : Fin 4 → Band.Mat d) (C t η a : ℝ) : Prop :=
  ∀ {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ) (q p : B ≃⋆ₐ[ℂ] Mat A d), θ 1 = 1 → τ 1 = 1 →
    (∀ x y, θ (x*y) = θ (y*x)) → (∀ x y, τ (x*y) = τ (y*x)) →
    (∀ Y, (d:ℝ)*(τ Y).re = ∑ i, (θ (q Y i i)).re) →
    (∀ Y i, p Y i i = read (probe g i) (q Y)) →
    ∀ R' : Fin 4 → B, (∀ i, q (R' i) = tensor (R i) 1) →
    Projections R' → ‖cfc D.g (∑ i, R' i)‖ ≤ a →
    ∀ Q : Fin d → A, (∀ i, IsStarProjection (Q i)) →
      TrialEstimate θ τ p H g Q D R' C t η

end SynchronousBinary.Tsirelson.Response.Lift
