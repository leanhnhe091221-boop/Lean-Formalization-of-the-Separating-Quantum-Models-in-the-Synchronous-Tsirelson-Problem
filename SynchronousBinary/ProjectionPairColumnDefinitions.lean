import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The actual operator column used in the clock's two-projection decomposition. -/
noncomputable section
namespace SynchronousBinary.ProjectionDifference
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def pairColumn (E X V : A) : A :=
  Real.sqrt (1/2) • (CFC.sqrt (E-X)+V*CFC.sqrt (E+X))

end SynchronousBinary.ProjectionDifference
