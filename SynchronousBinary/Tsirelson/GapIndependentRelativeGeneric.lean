import SynchronousBinary.Tsirelson.GapIndependentRelativeArrays
import SynchronousBinary.Tsirelson.WordGenericPoint

/-! Assemble the full tuple of scale-invariant spectral data before
choosing a primitive element. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.InverseChart
open SynchronousBinary.Tsirelson.Word Matrix
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 450000

variable {n : ℕ} {x z : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n} {w : GapVector → Rigid.Weights n}
  {U : GapVector → Rigid.Mat n}

theorem relative_normalized (T : InverseChart r f (arrayM w U f) (arrayR w U f) x)
    (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (hw : Matches (w (T.params z)) (pad8 (T.params z)))
    (hu : U (T.params z) * (U (T.params z))ᵀ = 1)
    (hd : physicalK (w (T.params z)) (pad8 (T.params z)) * U (T.params z) =
      U (T.params z) * diagonal (r (T.params z)))
    (j : FunctionIndex (Unused f)) :
    IsAlgebraic (relativeField z) (T.chart.normalized z j) := by
  rcases j with j | (⟨i,j⟩ | ⟨i,j⟩)
  · exact T.relative_unused hz hi j
  · exact (T.relative_arrays hz hi hw hu hd i j).1
  · exact (T.relative_arrays hz hi hw hu hd i j).2

end SynchronousBinary.Tsirelson.AppendixA.InverseChart
