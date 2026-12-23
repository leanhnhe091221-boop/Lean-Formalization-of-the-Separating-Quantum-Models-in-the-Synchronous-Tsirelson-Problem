import SynchronousBinary.Eight.Words.IntervalWordDistributionDefinitions
import SynchronousBinary.Eight.Kernels.KernelMixtureDefinitions

/-! Finite atomic integration for the actual interval readings and their
prescribed periodic mixtures. These definitions contain only finite sums. -/
noncomputable section
namespace SynchronousBinary.IntervalWord
open scoped BigOperators

def empiricalFunctional {m : ℕ} (S : Finset ℕ) (p : Fin m → ℕ → ℝ) (R : ℕ) (j : Fin m) :
    PeriodicKernel.AtomicFunctional where
  toFun := empirical S p R j
  map_add' f g := by simp [empirical,Finset.sum_add_distrib,add_div]
  map_smul' c f := by simp [empirical,← Finset.mul_sum,mul_div_assoc]

def periodMixture (S : Finset ℕ) (p : ℕ → ℝ) : PeriodicKernel.AtomicFunctional :=
  ∑ l∈S, p l • PeriodicKernel.sigma l

end SynchronousBinary.IntervalWord
