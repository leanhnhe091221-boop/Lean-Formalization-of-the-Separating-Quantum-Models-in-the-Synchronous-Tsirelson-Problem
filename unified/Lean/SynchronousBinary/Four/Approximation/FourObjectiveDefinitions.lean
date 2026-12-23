import SynchronousBinary.Definitions.Tables
import SynchronousBinary.Four.Approximation.FourWeightDefinitions

/-! The ten-coordinate separating functional used in the paper. -/
noncomputable section
namespace SynchronousBinary.FourGraded

def edgeMoments (m : Moments (Fin 4)) : Fin 6 → ℝ :=
  ![m 0 1,m 0 2,m 0 3,m 1 2,m 1 3,m 2 3]

def fourObjective (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (m : Moments (Fin 4)) : ℝ :=
  (∑ i, b i*m i i) + ∑ e, a e*edgeMoments m e

end SynchronousBinary.FourGraded
