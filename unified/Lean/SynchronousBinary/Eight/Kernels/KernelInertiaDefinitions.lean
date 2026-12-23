import SynchronousBinary.Eight.Kernels.PeriodicKernelDefinitions
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
namespace SynchronousBinary.PeriodicKernel

abbrev AtomicFunctional := (ℝ → ℝ) →ₗ[ℝ] ℝ

/-- The actual iterated integral of the rational kernel. -/
def kernelForm : LinearMap.BilinForm ℝ AtomicFunctional :=
  LinearMap.mk₂ ℝ (fun μ ν => μ (fun x => ν (fun y => weightKernel 256 x y)))
    (by intros; rfl) (by intros; rfl)
    (by
      intro μ ν η
      change μ ((fun x => ν (fun y => weightKernel 256 x y))+
        (fun x => η (fun y => weightKernel 256 x y)))=_
      exact map_add μ _ _)
    (by
      intro c μ ν
      change μ (c • (fun x => ν (fun y => weightKernel 256 x y)))=_
      exact map_smul μ c _)

def orbitSpan (S : Finset ℕ) : Submodule ℝ AtomicFunctional :=
  Submodule.span ℝ (sigma '' (S : Set ℕ))

end SynchronousBinary.PeriodicKernel
