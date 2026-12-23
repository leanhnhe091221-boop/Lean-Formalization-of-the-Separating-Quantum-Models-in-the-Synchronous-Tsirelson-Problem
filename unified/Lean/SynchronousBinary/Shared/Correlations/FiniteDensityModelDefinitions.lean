import SynchronousBinary.Shared.Correlations.FiniteTensorCoordinates
import SynchronousBinary.Definitions.FiniteTensorStrategy
import Mathlib.Analysis.Matrix.Order

/-! A concrete finite tracial model: a normalized positive matrix commuting with all projections. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open scoped MatrixOrder ComplexOrder

def FiniteDensityRealizable {ι : Type*} (p : Table ι) : Prop :=
  ∃ (d : ℕ), 0<d ∧ ∃ (ρ : Matrix (Fin d) (Fin d) ℂ), 0≤ρ ∧ ρ.trace=1 ∧
    ∃ P : ι → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, IsStarProjection (P i)) ∧ (∀ i, Commute (P i) ρ) ∧
      ∀ i j a b, p i j a b=
        (CommutingStrategy.outcome (P i) a*CommutingStrategy.outcome (P j) b*ρ).trace.re

end SynchronousBinary.QuantumCorrelations
