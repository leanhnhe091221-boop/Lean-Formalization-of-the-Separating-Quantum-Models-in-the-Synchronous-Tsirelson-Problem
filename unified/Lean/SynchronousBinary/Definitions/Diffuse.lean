import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

noncomputable section
namespace SynchronousBinary.VonNeumannProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Diffuse (M : VonNeumannAlgebra H) : Prop :=
  ∀ P : M.toStarSubalgebra, IsStarProjection P → P≠0 →
    ∃ Q : M.toStarSubalgebra, IsStarProjection Q ∧ Q≤P ∧ Q≠0 ∧ Q≠P

end SynchronousBinary.VonNeumannProjection
