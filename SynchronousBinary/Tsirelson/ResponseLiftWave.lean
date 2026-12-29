import SynchronousBinary.Tsirelson.ResponseLiftCorner
import SynchronousBinary.Tsirelson.EmbeddingWave

/-! §12.3. The matrix variational comparison with an actual clipped-wave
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
variable {d k : ℕ}

theorem lower_from_wave [NeZero k] (hd : 0 < d) (H : V d →L[ℝ] V d)
    (g : Fin d → V d) (l : Fin d → ℝ) (s : Fin d → ℝ) (hi : Function.Injective s)
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 4) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ i j, i ≠ j → |(s i - s j)⁻¹| ≤ L)
    {U μ β κ δ η : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ i, ∃ n : ℤ, |invCurve U μ β (s i) / δ - n - κ / rad μ β (s i) * (-l) i| ≤ κ*η)
    (X : CMatrix (d*k)) (hx : IsSelfAdjoint X) {V : ℝ} (hv : hsNorm X ≤ V)
    (hl : 0 ≤ anchor k s + (κ*δ) • X)
    (hu : anchor k s + (κ*δ) • X ≤ (4 : ℝ) • (1 : CMatrix (d*k)))
    (Y : Mat (CMatrix k) d) (smooth cost e r err : ℝ)
    (hr : ∀ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) →
      pair (matrixTrace k) (center Q) (block X) ≤
        pair (matrixTrace k) (center Q) (fun i => read (g i).val Y) + r)
    (hsm : ∀ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) →
      bilinearLift H (matrixTrace k) (amp (riesz H g) (center Q)) Y -
        bilinearLift H (matrixTrace k) (amp (riesz H g) (center Q)) (amp (riesz H g) (center Q)) / 2 ≤
        smooth + e)
    (hc : let f := clippedWave U μ β κ δ
          smooth + (d:ℝ) * (normalizedTrace (cfc f (anchor k s + (κ*δ) • X)) -
            normalizedTrace (cfc f (anchor k s))).re / (κ*δ)^2 +
            e + (totalError (-l) L V κ δ η + r) ≤ cost + err) :
    ∃ Q : Fin d → CMatrix k, (∀ i, IsStarProjection (Q i)) ∧
      LowerEstimate H g (matrixTrace k) Q l cost err := by
  exact lower_from_corner H g l X hx Y smooth _ cost e _ r err
    (Blocks.matrix_corner hd s (-l) hi hs hL hg hm hb hk hδ hp X hx hv hl hu)
    hr hsm hc

end SynchronousBinary.Tsirelson.Response.Lift
