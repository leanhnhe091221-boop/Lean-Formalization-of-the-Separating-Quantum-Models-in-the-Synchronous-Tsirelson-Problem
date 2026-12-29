import SynchronousBinary.Tsirelson.PermuteChartDegree
import SynchronousBinary.Tsirelson.GapIndependentRelativeScale
import SynchronousBinary.Tsirelson.AppendixAArrays

/-! The physical arrays realize the coefficient data on the local chart. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.InverseChart
open Matrix Permute _root_.SynchronousBinary.Tsirelson.Word
open scoped Classical
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ} {x z : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n} {w : GapVector → Rigid.Weights n}
  {U : GapVector → Rigid.Mat n}
  (T : InverseChart r f (arrayM w U f) (arrayR w U f) x)

theorem physical_coefficients (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (hm : Matches (w (T.params z)) (pad8 (T.params z)))
    (hu : U (T.params z) * (U (T.params z))ᵀ = 1)
    (hd : physicalK (w (T.params z)) (pad8 (T.params z)) * U (T.params z) =
      U (T.params z) * diagonal (r (T.params z))) : T.CoefficientData z := by
  have ha := T.independent_params hz hi
  have hr := (T.good z hz).2.2
  have he := (T.good z hz).2.1.1
  let A := formAt w (T.params z)
  let V := U (T.params z)
  let o := f none
  refine ⟨fun i => Rotation.M A V o i i,
    fun i j => -2 * Rotation.M A V o i j - 2 * Rotation.R A V o i j,
    Rotation.ratioScale hm ha hr he hu hd o, Rotation.diagonalOrbit hm ha hr he hu hd o,
    fun i => ?_, fun i => ?_⟩
  · rw [T.M_eq]; rfl
  · rw [T.M_eq,T.R_eq]; rfl

end SynchronousBinary.Tsirelson.AppendixA.InverseChart
