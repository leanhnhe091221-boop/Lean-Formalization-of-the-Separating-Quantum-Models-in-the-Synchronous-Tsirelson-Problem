import SynchronousBinary.Eight.Kernels.KernelInertiaDefinitions

noncomputable section
namespace SynchronousBinary.PeriodicKernel
open scoped BigOperators

/-- The finite atomic mixture with the specified coefficients. -/
def mixture (S : Finset ℕ) (a : S → ℝ) : AtomicFunctional := ∑ l, a l • sigma l

def orbitMean (S : Finset ℕ) : AtomicFunctional :=
  mixture S (fun _ => 1/(Fintype.card S:ℝ))

end SynchronousBinary.PeriodicKernel
