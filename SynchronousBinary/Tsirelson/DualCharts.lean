import SynchronousBinary.Tsirelson.DualReflection
import SynchronousBinary.Tsirelson.DualSource

/-! §16.3. Local analytic input to the five-dimensional variation. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open AppendixB

def spectralRank : Rank := Equiv.ofBijective AppendixB.order AppendixB.order_bijective

variable {V : Type} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]

def Expansion (K : Moments (Fin 4)) (p : Rank) (κ : Ix → ℝ) (F : EntryForm)
    (θ : V →ₚ[ℂ] ℂ) (c C t : ℝ) (S : Fin 4 → V) (E : Ix → Ix → V) (X : V) : Prop :=
  |objective K θ S - (c + t * slope p κ θ (units E X) +
    t^2 * amplified F θ.toLinearMap (units E X) / 2)| ≤ C*t^3

/-- Uniform Taylor estimate on a bounded tangent ball. In the reverse
direction only the law of the displacement is required, so conjugating
the tuple during the choice of a chart is allowed. -/
def Charts (K : Moments (Fin 4)) (p : Rank) (κ : Ix → ℝ) (F : EntryForm) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ c C ε : ℝ, 0 < ε ∧
  ∀ {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (θ : B →ₚ[ℂ] ℂ), θ 1 = 1 → (∀ a b, θ (a*b) = θ (b*a)) →
    (∀ a, θ (star a*a) = 0 → a = 0) →
    ∀ t : ℝ, 0 < t → t < ε →
    (∀ (E : Ix → Ix → B), Rigid.MatrixUnits (n := 2) E →
      ∀ X : B, IsSelfAdjoint X → ‖X‖ ≤ R → (∑ i, units E X i i) = 0 →
      ∃ S : Fin 4 → B, Symmetries S ∧ (∑ i, S i) = affine (4/5) t X ∧
        Expansion K p κ F θ c C t S E X) ∧
    (∀ S : Fin 4 → B, Symmetries S → ∀ Y : B, IsSelfAdjoint Y → ‖Y‖ ≤ R →
      (∑ i, S i) = affine (4/5) t Y →
      ∃ (E : Ix → Ix → B) (X : B), Rigid.MatrixUnits (n := 2) E ∧
        IsSelfAdjoint X ∧ (∑ i, units E X i i) = 0 ∧
        (∀ k : ℕ, (θ (X^k)).re = (θ (Y^k)).re) ∧ Expansion K p κ F θ c C t S E X)

end SynchronousBinary.Tsirelson.Dual.Clusters
