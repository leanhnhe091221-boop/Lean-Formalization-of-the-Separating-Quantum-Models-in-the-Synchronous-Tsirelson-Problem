import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Classes

/-! The actual exponential conjugation curve used to remove spectral blocks. -/
noncomputable section
namespace SynchronousBinary.UnitaryConjugation
variable {A : Type*} [CStarAlgebra A]

def orbit (K X : A) (t : ℝ) : A :=
  NormedSpace.exp (t • K)*X*NormedSpace.exp (t • (-K))

end SynchronousBinary.UnitaryConjugation
