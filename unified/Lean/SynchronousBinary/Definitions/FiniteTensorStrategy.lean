import SynchronousBinary.Definitions.CommutingStrategy
import SynchronousBinary.Definitions.TensorSpaces

/-! Finite-dimensional quantum tables are defined by actual local projection operators
and a unit vector in their Hilbert tensor product. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open GrowthAnalysis
open scoped TensorProduct
variable {ι : Type*}

def tensorTable {d e : ℕ} (E : ι → LocalSpace d →L[ℂ] LocalSpace d)
    (F : ι → LocalSpace e →L[ℂ] LocalSpace e) (ψ : BipartiteSpace d e) : Table ι :=
  fun i j a b => (inner ℂ ψ (TensorProduct.mapL
    (CommutingStrategy.outcome (E i) a) (CommutingStrategy.outcome (F j) b) ψ)).re

def FiniteTensorRealizable (p : Table ι) : Prop :=
  ∃ d e : ℕ, 0<d ∧ 0<e ∧
    ∃ (E : ι → LocalSpace d →L[ℂ] LocalSpace d)
      (F : ι → LocalSpace e →L[ℂ] LocalSpace e) (ψ : BipartiteSpace d e),
      (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧
      ‖ψ‖=1 ∧ tensorTable E F ψ=p

end SynchronousBinary.QuantumCorrelations
