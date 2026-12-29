import SynchronousBinary.Tsirelson.HornRankPolar
import SynchronousBinary.Tsirelson.HornBlockDef

/-! Exact flags and the weighted intersection estimate. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Matrix
open scoped ComplexOrder

variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {D : ℕ}

def PreciseFlags (τ : B →ₚ[ℂ] ℂ) (E : Fin 3 → Fin (D+1) → B) (η : ℝ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (_ : Nonempty G)
    (V : Fin 3 → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin D × G))),
    (∀ j, Monotone (V j)) ∧ (∀ j p, p ≤ D → Module.finrank ℂ (V j p) = p * Fintype.card G) ∧
    ∀ W : Submodule ℂ (EuclideanSpace ℂ (Fin D × G)),
    ∑ j, ∑ a, (τ (E j a)).re * Module.finrank ℂ ↥(V j a.val ⊓ W) ≤
      (Module.finrank ℂ W : ℝ) + η * D * Fintype.card G

end SynchronousBinary.Tsirelson.Weighted.Horn
