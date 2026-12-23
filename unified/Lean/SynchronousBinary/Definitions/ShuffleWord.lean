import SynchronousBinary.Definitions.FiniteModel
import SynchronousBinary.Definitions.Diffuse
import SynchronousBinary.Definitions.Factor
import SynchronousBinary.Definitions.MatrixTrace

/-! Three letters, selfadjoint matrix approximants of arbitrary norm. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis
open scoped ComplexOrder

namespace Shuffle

abbrev Index := Multiset (Fin 3)

def content {r : ℕ} (w : Fin r → Fin 3) : Index := List.ofFn w

/-- Sum of all words with the specified multiplicities, counting each once. -/
def bmv {A : Type*} [Ring A] (X : Fin 3 → A) (α : Index) : A :=
  ∑ w : Fin α.card → Fin 3 with content w = α, ((List.ofFn w).map X).prod

end Shuffle

/-- The three-variable selfadjoint matrix formulation of the
shuffle-word-embedding conjecture. The matrices need not be contractions. -/
def SelfAdjointShuffleConjecture : Prop :=
  ∀ (M : FiniteModel), VonNeumannFactor.IsFactor M.algebra →
    VonNeumannProjection.Diffuse M.algebra →
    ∀ X : Fin 3 → M.algebra.toStarSubalgebra, (∀ i, IsSelfAdjoint (X i)) → (∀ i, ‖X i‖ ≤ 1) →
      ∀ F : Finset Shuffle.Index, (∀ α ∈ F, 0 < α.card) → ∀ ε : ℝ, 0 < ε →
        ∃ d : ℕ, 0 < d ∧ ∃ Y : Fin 3 → CMatrix d, (∀ i, IsSelfAdjoint (Y i)) ∧
          ∀ α ∈ F, ‖M.trace (Shuffle.bmv X α) - normalizedTrace (Shuffle.bmv Y α)‖ < ε

end SynchronousBinary.Six
