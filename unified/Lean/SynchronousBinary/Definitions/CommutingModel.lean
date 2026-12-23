import SynchronousBinary.Definitions.CommutingStrategy

/-! Actual commuting-operator realizability, with no tracial or approximation hypothesis. -/
noncomputable section
namespace SynchronousBinary.QuantumCorrelations

def CommutingRealizable {ι : Type} (p : Table ι) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
    ∃ (E F : ι → H →L[ℂ] H) (Ω : H),
      ‖Ω‖=1 ∧ (∀ i, IsStarProjection (E i)) ∧ (∀ i, IsStarProjection (F i)) ∧
      (∀ i j, Commute (E i) (F j)) ∧ CommutingStrategy.table E F Ω=p

end SynchronousBinary.QuantumCorrelations
