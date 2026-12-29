import SynchronousBinary.RepresentedAmplifiedTrace
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! A matrix over the three spectral flags with small right kernel
relative to their sum. The column weights can be arbitrary scalars. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open scoped ComplexOrder

def BlockRank {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {D : ℕ} (τ : B →ₚ[ℂ] ℂ) (E : Fin 3 × Fin D → B) (η : ℝ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (_ : Nonempty G)
    (U : Matrix (Fin D × G) ((Fin 3 × Fin D) × G) ℂ),
  ∀ K : Matrix ((Fin 3 × Fin D) × G) ((Fin 3 × Fin D) × G) B, IsStarProjection K →
    K * Matrix.diagonal (fun j => E j.1) = K →
    Matrix.of (fun i j => U i j • E j.1) * K = 0 →
    ∑ j, (τ (K j j)).re ≤ η * D * Fintype.card G

end SynchronousBinary.Tsirelson.Weighted.Horn
