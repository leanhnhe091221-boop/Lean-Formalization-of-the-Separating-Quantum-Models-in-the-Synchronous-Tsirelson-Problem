import SynchronousBinary.Tsirelson.UnbalancedStable
import SynchronousBinary.FourWeightDefinitions

open Module
namespace SynchronousBinary.Tsirelson.FourSubspaces

/-- The injectivity assertion for (3.8), written on maps with the
prescribed image and kernel conditions. -/
def kernelCondition (a : Fin 6 → ℝ) (D : ℕ) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    finrank ℂ V ≤ D → ∀ X : Fin 4 → Submodule ℂ V, Stable X →
    (∑ i, finrank ℂ (X i)) < 2 * finrank ℂ V →
    ∀ (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → V →ₗ[ℂ] V),
    (∀ i v, F i v ∈ X i) →
    (∀ i, ∀ v ∈ X (σ i), F i v = 0) →
    (∀ i, ∀ v ∈ X (σ i), (∑ j, ((FourGraded.sixWeights a i j : ℝ) : ℂ) • F j v) ∈ X i) →
    ∀ i v, F i v = 0

end SynchronousBinary.Tsirelson.FourSubspaces
