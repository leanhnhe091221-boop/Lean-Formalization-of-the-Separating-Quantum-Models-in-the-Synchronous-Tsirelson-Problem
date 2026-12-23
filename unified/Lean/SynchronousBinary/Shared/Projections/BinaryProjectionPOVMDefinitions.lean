import SynchronousBinary.Shared.Projections.POVMMomentDefinitions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! The binary effects associated to a projection family, with explicit scalar weight. -/
noncomputable section
namespace SynchronousBinary
variable {I A : Type*} [CStarAlgebra A]

def binaryProjectionEffects (P : I → A) (c : ℝ) : I × Bool → A :=
  fun u => (c:ℂ) • (if u.2 then P u.1 else 1-P u.1)

end SynchronousBinary
