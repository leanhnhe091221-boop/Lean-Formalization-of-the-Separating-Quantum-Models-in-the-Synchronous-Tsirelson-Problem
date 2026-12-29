import SynchronousBinary.Tsirelson.ContrastRotation
import SynchronousBinary.Tsirelson.ResponseLiftTracialWave

/-! §12.3. Quantitative interface between the physical tangent lift
and the two score comparisons. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid Rigid.LinearRepair Blocks Threshold Filter Topology
open GlobalCritical TracialUltrapower
open Phys (V response amp riesz bilinearLift)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix.Norms.Frobenius CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
variable {d : ℕ} {A B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def TrialEstimate (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ) (p : B ≃⋆ₐ[ℂ] Mat A d)
    (H : V d →L[ℝ] V d) (g : Fin d → V d) (Q : Fin d → A)
    (D : GlobalCritical.Data) (R : Fin 4 → B) (C t η : ℝ) : Prop :=
  ∃ W : Fin 4 → B, TangentBound R W C ∧
    (d:ℝ)*D.bilin τ R W W ≤
      bilinearLift H θ (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) + η ∧
    pair θ (center Q) (fun i => read (g i).val (amp (riesz H g) (center Q))) =
      pair θ (center Q) (fun i => p (∑ j, W j) i i) ∧
    ∀ P : Fin 4 → B, Projections P → (∀ i, two τ (P i-R i) ≤ C*t) →
      pair θ (center Q) (fun i => p (∑ j, t⁻¹ • (P j-R j)) i i) ≤
        (d:ℝ)*D.bilin τ R W (t⁻¹ • (P-R)) + η

end SynchronousBinary.Tsirelson.Response.Lift
