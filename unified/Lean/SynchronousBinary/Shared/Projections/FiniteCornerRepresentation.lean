import SynchronousBinary.Shared.Projections.CornerRepresentation
import SynchronousBinary.Eight.Compression.StarEquivTraceTransfer
import SynchronousBinary.Definitions.Factor

/-! The represented endpoint corner is a concrete factor with an actual
normalized faithful positive cyclic trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.OperatorCorner
open ProjectionCorner VonNeumannFactor
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem represented_finite_corner (M : VonNeumannAlgebra H)
    (L : M.toStarSubalgebra) (hL : IsStarProjection L)
    (hc : ∀ z : Corner L hL, (∀ a : Corner L hL, Commute z a) → ∃ c : ℂ, z=c • (1:Corner L hL))
    (σ : Corner L hL →ₗ[ℂ] ℂ) (h1 : σ 1=1) (htr : ∀ a b, σ (a*b)=σ (b*a))
    (hpos : ∀ a, 0≤σ (star a*a)) (hf : ∀ a, σ (star a*a)=0 → a=0) :
    let K := (L:H →L[ℂ] H).range.topologicalClosure
    ∃ (N : VonNeumannAlgebra K) (Ψ : Corner L hL ≃⋆ₐ[ℂ] N.toStarSubalgebra)
      (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
      K.starProjection=(L:H →L[ℂ] H) ∧ IsFactor N ∧
      (∀ a, extend K (Ψ a:K →L[ℂ] K)=((a:M.toStarSubalgebra):H →L[ℂ] H)) ∧
      (∀ a, ρ (Ψ a)=σ a) ∧ ρ 1=1 ∧
      (∀ a b, ρ (a*b)=ρ (b*a)) ∧ (∀ a, ρ (star a*a)=0 → a=0) := by
  obtain ⟨N,Ψ,hK,hΨ⟩ := exists_von_neumann_corner M L hL
  obtain ⟨ρ,hρ,hρ1,hρtr,hρfaith⟩ := transfer_positive_trace Ψ σ h1 htr hpos hf
  exact ⟨N,Ψ,ρ,hK,transfer_scalar_center Ψ hc,hΨ,hρ,hρ1,hρtr,hρfaith⟩

end SynchronousBinary.OperatorCorner
