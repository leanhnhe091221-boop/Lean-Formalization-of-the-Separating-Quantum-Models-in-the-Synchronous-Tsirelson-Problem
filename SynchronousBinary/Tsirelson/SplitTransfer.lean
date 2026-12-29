import SynchronousBinary.Tsirelson.SplitCycle
import SynchronousBinary.Tsirelson.WeightedOdd

/-! Transfer of quadratic scores, with the one-variable laws expressed by
all their moments. The comparison variables live in the matrix tracial quotient. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

def PairScore (τ : A →ₗ[ℂ] ℂ) (t : ℝ) (X : Fin 5 → A) : ℝ :=
  (τ ((X 3 - X 1 - (t:ℂ) • X 0)^2)).re +
  (τ ((X 4 - X 2 + (t:ℂ) • X 0)^2)).re -
  2*(Cycle.φ⁻¹)^3*(τ (X 1 * X 2)).re

def PairTransfers (τ : A →ₗ[ℂ] ℂ) (t : ℝ) : Prop :=
  ∀ X : Fin 5 → A, (∀ i, IsSelfAdjoint (X i)) →
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
      (Y : Fin 5 → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsSelfAdjoint (Y i)) ∧
      (∀ i (k : ℕ), (matrixUltratrace d hd (hyperfilter ℕ) ((Y i)^k)).re =
        (τ ((X i)^k)).re) ∧
      PairScore (matrixUltratraceLinear d hd (hyperfilter ℕ)) t Y ≤ PairScore τ t X

def bil (τ : A →ₗ[ℂ] ℂ) (M : Matrix ι κ ℝ) (X : ι → A) (Y : κ → A) :=
  ∑ i, ∑ j, M i j * (τ (X i * Y j)).re

def score (τ : A →ₗ[ℂ] ℂ) (M : Matrix ι ι ℝ) (X : ι → A) := bil τ M X X

def Transfer (τ : A →ₗ[ℂ] ℂ) (M : Matrix ι ι ℝ) : Prop :=
  ∀ X : ι → A, (∀ i, IsSelfAdjoint (X i)) →
    ∃ (d : ℕ → ℕ) (hd : ∀ k, 0 < d k)
      (Y : ι → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      (∀ i, IsSelfAdjoint (Y i)) ∧
      (∀ i (k : ℕ), (matrixUltratrace d hd (hyperfilter ℕ) ((Y i)^k)).re =
        (τ ((X i)^k)).re) ∧
      score (matrixUltratraceLinear d hd (hyperfilter ℕ)) M Y ≤ score τ M X

def combine (M : Matrix ι κ ℝ) (Y : κ → A) (i : ι) := ∑ j, (M i j : ℂ) • Y j

end SynchronousBinary.Tsirelson.Split
