import SynchronousBinary.Eight.Clocks.ClockCoordinateDefinitions
import SynchronousBinary.Eight.Clocks.ClockPartitionDefinitions

/-! The normalized partition columns on arbitrary complex Hilbert multiplicities. -/
noncomputable section
namespace SynchronousBinary.ClockSubspace
open ClockCoordinates
variable {I J H : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def embedding (p : I → J) (x : I → ℝ) : Fiber J H →L[ℂ] Space I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I ⊕ I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun r => (ClockPartition.coefficient p x r:ℂ) •
      coordinate (Sum.elim p p r))

def projection [CompleteSpace H] (p : I → J) (x : I → ℝ) : Space I H →L[ℂ] Space I H :=
  (embedding p x).comp (embedding p x).adjoint

end SynchronousBinary.ClockSubspace
