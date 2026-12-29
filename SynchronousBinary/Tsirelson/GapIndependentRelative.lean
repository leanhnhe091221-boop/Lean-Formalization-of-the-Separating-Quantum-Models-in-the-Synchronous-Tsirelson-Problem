import SynchronousBinary.Tsirelson.GapIndependent
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure

/-! Appendix A.3. Seven ratios of reciprocal gaps give independent
coordinates on the quotient by common dilation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open AlgebraicIndependent
set_option maxHeartbeats 450000

def relativeField (z : Fin 8 → ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (Set.range (fun i => z 7 / z i))

end SynchronousBinary.Tsirelson.Word
