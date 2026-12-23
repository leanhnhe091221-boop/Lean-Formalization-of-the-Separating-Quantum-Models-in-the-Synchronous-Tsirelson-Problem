import SynchronousBinary.Definitions.OperatorSupport

/-! A concrete factor has scalar center. This definition does not assume
projection comparison or equivalence of equal-trace projections. -/
noncomputable section
namespace SynchronousBinary.VonNeumannFactor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ z : M.toStarSubalgebra, (∀ a : M.toStarSubalgebra, Commute z a) →
    ∃ c : ℂ, z=c • (1 : M.toStarSubalgebra)

end SynchronousBinary.VonNeumannFactor
