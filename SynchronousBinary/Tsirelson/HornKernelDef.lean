import SynchronousBinary.Tsirelson.SmoothTraceRemainder
import SynchronousBinary.Tsirelson.CornerPhaseOrbit

/-! A trace estimate for a matrix with a high-girth labelling. The
hypotheses involve only products up to a prescribed finite length. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open scoped ComplexOrder CStarAlgebra

def KernelEstimate (η ε : ℝ) (N D₀ : ℕ) : Prop :=
  ∀ {I B : Type} [Fintype I] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
    ∀ {D : ℕ}, D₀ ≤ D → ∀ (X : I → B) (P K : B),
      (∀ i, IsSelfAdjoint (X i)) →
      (∀ i, X i * X i * X i = (1/(D:ℝ)) • X i) →
      (∀ v w : List I, v.length ≤ N → w.length ≤ N →
        v.IsChain (· ≠ ·) → w.IsChain (· ≠ ·) → v ≠ w →
        τ (star (v.map X).prod * (w.map X).prod) = 0) →
      P ≤ 1 →
      (∑ i, X i * X i) ≤ (3:ℝ) • (1:B) →
      ‖τ.toPreGNS ((∑ i, X i * X i) - P)‖ ≤ ε →
      IsStarProjection K → K * (∑ i, X i * X i) = K → K * (∑ i, X i) = 0 →
      (τ K).re ≤ η

end SynchronousBinary.Tsirelson.Weighted.Horn
