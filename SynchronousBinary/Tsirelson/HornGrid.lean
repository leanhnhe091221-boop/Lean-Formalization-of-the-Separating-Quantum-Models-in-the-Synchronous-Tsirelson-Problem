import SynchronousBinary.Tsirelson.WeightedTriangle
import SynchronousBinary.Tsirelson.RigidTraceMatrix

/-! A mass at a/D contributes to the first a columns of the dual grid. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {D : ℕ} {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

structure Partition (A : Type) [CStarAlgebra A] (n : ℕ) where
  P : Fin n → A
  proj : ∀ i, IsStarProjection (P i)
  orth : ∀ i j, i ≠ j → P i * P j = 0
  total : ∑ i, P i = 1

def Partition.diag {n : ℕ} (R : Partition A n) (w : Fin n → ℝ) : A :=
  ∑ i, w i • R.P i

def Partition.grid (R : Partition A (D+1)) : A :=
  R.diag fun a => (a.val : ℝ) / D

def Partition.tail (R : Partition A (D+1)) (τ : A →ₚ[ℂ] ℂ) (p : Fin D) : ℝ :=
  ∑ a, if p.val < a.val then (τ (R.P a)).re else 0

def Uniform {d : ℕ} (B : Partition (CMatrix d) D) : Prop :=
  ∀ p, (normalizedTrace (B.P p)).re = 1 / (D:ℝ)

def Exchange (C : ∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (ε : ℝ) (D₀ : ℕ), 0 < ε ∧
    ∀ {D : ℕ}, 0 < D → D₀ ≤ D →
    ∀ {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    C A → ∀ (τ : A →ₚ[ℂ] ℂ),
    τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
    ∀ E : Fin 3 → Partition A (D+1),
      ‖τ.toPreGNS ((∑ j, (E j).grid) - 1)‖ ≤ ε →
    ∃ (d : ℕ) (_ : 0 < d) (B : Fin 3 → Partition (CMatrix d) D),
      (∀ j, Uniform (B j)) ∧
      hsNorm ((∑ j, (B j).diag ((E j).tail τ)) - 1) ≤ η

def GridApprox : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in Filter.atTop,
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ),
    τ 1 = 1 → (∀ x y, τ (x*y) = τ (y*x)) →
    ∀ E : Fin 3 → Partition N.toStarSubalgebra (D+1),
      ‖(∑ j, (E j).grid) - 1‖ ≤ 3 / (D:ℝ) →
    ∃ (d : ℕ) (_ : 0 < d) (Y : Fin 3 → CMatrix d),
      (∀ j, IsSelfAdjoint (Y j)) ∧ (∀ j, ‖Y j‖ ≤ 1) ∧
      hsNorm ((∑ j, Y j) - 1) ≤ η ∧
      ∀ j (k : ℕ), |(normalizedTrace ((Y j)^k)).re - (τ ((E j).grid^k)).re| ≤ 1 / (D:ℝ)

end SynchronousBinary.Tsirelson.Weighted.Horn
