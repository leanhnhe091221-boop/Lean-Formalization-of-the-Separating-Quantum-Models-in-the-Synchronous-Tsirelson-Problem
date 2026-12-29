import SynchronousBinary.Tsirelson.FiveReady
import SynchronousBinary.Tsirelson.ThresholdTargets
import SynchronousBinary.Tsirelson.RestrictedFactor
import SynchronousBinary.NormalTracialMomentDefinitions
import Mathlib.Tactic

/-! The position score transfer statement (10.9)–(10.10). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Threshold
open Word
open scoped ComplexOrder

def PositionTransferFive (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ) : Prop :=
  ∀ (m : Fin 5 → ℕ), m 0 = m 1 → 1 ≤ m 0 → m 0 < m 4 → m 2 = 0 → m 3 = 0 →
  ∀ (u : Fin 5 → ℝ) (f : Pos m → ℝ),
    (∀ i, i = 0 ∨ i = 4 → ∀ k : ℕ, ∀ hk : k < m i,
      f ⟨i, ⟨k+1, by omega⟩⟩ - f ⟨i, ⟨k, by omega⟩⟩ =
        u i + ∑ j ∈ Finset.univ.erase i,
          if k < m j then (t i - t j) * ((m j : ℝ) - k - 1) + t i - C i j else 0) →
  ∀ η : ℝ, 0 < η → η < Fintype.card (Pos m) →
  ∀ (X : Moments (Pos m)) (r : NormalTracialRealization X),
    VonNeumannFactor.IsFactor r.algebra → Five.Ready (Five.space r) →
    (∑ i, r.projections i) = (η : ℂ) • 1 →
    (∀ k : Fin (m 1+1), 0 < k.val → r.projections ⟨1, k⟩ = 0) →
  ∃ Y : Moments (Pos m), MatrixApproximable Y ∧
    (∀ k : Fin (m 1+1), 0 < k.val → Y ⟨1, k⟩ ⟨1, k⟩ = 0) ∧
    posScore m C t f Y ≤ posScore m C t f X

open Band
def SpectralTransferFive (n : ℕ) (C : Moments (Fin 4)) (b : Fin 4 → ℝ)
    (a : ℝ) (y : Fin n → ℝ) : Prop :=
  ∀ z : System, VonNeumannFactor.IsFactor z.2.algebra → Five.Ready (Five.space z.2) →
    ∃ w ∈ matrixLimits, thresholdScore w.2.trace C b a y w.2.projections ≤
      thresholdScore z.2.trace C b a y z.2.projections

namespace Positions
def CoreTransferFive (C : Fin 5 → Fin 5 → ℝ) (t : Fin 5 → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (b : Fin 4 → ℝ) (ℓ : ℝ) (X : Moments (K n)) (r : NormalTracialRealization X),
  VonNeumannFactor.IsFactor r.algebra → Five.Ready (Five.space r) →
  ∃ Y : Moments (K n), MatrixApproximable Y ∧ core n C t b ℓ Y ≤ core n C t b ℓ X
end Positions

end SynchronousBinary.Tsirelson.Threshold
