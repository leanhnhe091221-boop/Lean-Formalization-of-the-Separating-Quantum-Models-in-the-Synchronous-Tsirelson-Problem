import SynchronousBinary.Tsirelson.GapIndependentRelativeField
import SynchronousBinary.Tsirelson.AppendixAArrays
import SynchronousBinary.Tsirelson.WordGeneratorSpectralNormalized

/-! Normalized coefficients of a physical spectral chart are algebraic
over the seven independent ratios of gaps. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA.InverseChart
open SynchronousBinary.Tsirelson.Word Matrix
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000

variable {n : ℕ} {x z : GapVector} {r : GapVector → Rigid.Site n → ℝ}
  {f : Option (Fin 8) → Rigid.Site n} {w : GapVector → Rigid.Weights n}
  {U : GapVector → Rigid.Mat n}

theorem relative_arrays (T : InverseChart r f (arrayM w U f) (arrayR w U f) x)
    (hz : z ∈ T.chart.U) (hi : AlgebraicIndependent ℚ z)
    (hw : Matches (w (T.params z)) (pad8 (T.params z)))
    (hu : U (T.params z) * (U (T.params z))ᵀ = 1)
    (hd : physicalK (w (T.params z)) (pad8 (T.params z)) * U (T.params z) =
      U (T.params z) * diagonal (r (T.params z)))
    (i j : Fin 8) :
    IsAlgebraic (relativeField z) (T.chart.M z i j / z 7) ∧
    IsAlgebraic (relativeField z) (T.chart.R z i j / z 7) := by
  have h := Rotation.normalized_MR hw (T.independent_params hz hi) (T.good z hz).2.2
    (T.good z hz).2.1.1 hu hd (f none) (f (some i)) (f (some j))
  rw [T.M_eq,T.R_eq,Function.comp_apply,Function.comp_apply]
  exact ⟨T.to_relative hz hi h.1,T.to_relative hz hi h.2⟩

end SynchronousBinary.Tsirelson.AppendixA.InverseChart
