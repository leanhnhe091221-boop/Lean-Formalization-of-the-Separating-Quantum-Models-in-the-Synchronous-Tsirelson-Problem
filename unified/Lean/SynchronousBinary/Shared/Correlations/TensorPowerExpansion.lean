import SynchronousBinary.Shared.Correlations.CStarTensorDimension
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Noncommutative power expansion by repeated squaring. The order of each
factor is retained; commutativity is used only between the two representations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {I A B C H K : Type*}

def SquareIndex (I : Type*) : ℕ → Type _
  | 0 => I
  | n+1 => SquareIndex I n × SquareIndex I n

instance squareIndexFintype [Fintype I] (n : ℕ) : Fintype (SquareIndex I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype I)
  | succ n ih => exact @instFintypeProd _ _ ih ih

def squareFactors [Mul A] (a : I → A) : (n : ℕ) → SquareIndex I n → A
  | 0 => a
  | n+1 => fun p => squareFactors a n p.1 * squareFactors a n p.2

theorem sum_squareFactors [Fintype I] [Semiring A] (a : I → A) (n : ℕ) :
    (∑ j : SquareIndex I n, squareFactors a n j) = (∑ j, a j)^(2^n) := by
  induction n with
  | zero =>
    simp only [squareFactors, pow_zero, pow_one]
    apply Finset.sum_congr
    · apply Finset.ext
      intro j
      exact iff_of_true (Finset.mem_univ j) (Finset.mem_univ j)
    · intro j _; rfl
  | succ n ih =>
    change (∑ p : SquareIndex I n × SquareIndex I n,
      squareFactors a n p.1 * squareFactors a n p.2) = _
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, ih, pow_succ, pow_mul, pow_two]

section Representations
variable [Fintype I] [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [Fintype I] in
theorem squareFactors_product
    (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C) (hc : ∀ a b, Commute (α a) (β b))
    (a : I → A) (b : I → B) (n : ℕ) (j : SquareIndex I n) :
    α (squareFactors a n j) * β (squareFactors b n j) =
      squareFactors (fun i => α (a i)*β (b i)) n j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change α (squareFactors a n j.1 * squareFactors a n j.2) *
      β (squareFactors b n j.1 * squareFactors b n j.2) = _
    rw [map_mul, map_mul, (hc (squareFactors a n j.2) (squareFactors b n j.1)).mul_mul_mul_comm]
    exact congrArg₂ (·*·) (ih j.1) (ih j.2)

theorem represented_sum_squareFactors
    (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C) (hc : ∀ a b, Commute (α a) (β b))
    (a : I → A) (b : I → B) (n : ℕ) :
    (∑ j : SquareIndex I n, α (squareFactors a n j)*β (squareFactors b n j)) =
      (∑ j, α (a j)*β (b j))^(2^n) := by
  simp only [squareFactors_product α β hc, sum_squareFactors]

omit [Fintype I] in
theorem squareFactors_spatial
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (a : I → A) (b : I → B) (n : ℕ) (j : SquareIndex I n) :
    completedSpatial (π (squareFactors a n j)) (ρ (squareFactors b n j)) =
      squareFactors (fun i => completedSpatial (π (a i)) (ρ (b i))) n j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change completedSpatial (π (squareFactors a n j.1 * squareFactors a n j.2))
      (ρ (squareFactors b n j.1 * squareFactors b n j.2)) = _
    rw [map_mul, map_mul, completedSpatial_mul]
    exact congrArg₂ (·*·) (ih j.1) (ih j.2)

theorem spatial_sum_squareFactors
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (a : I → A) (b : I → B) (n : ℕ) :
    (∑ j : SquareIndex I n,
      completedSpatial (π (squareFactors a n j)) (ρ (squareFactors b n j))) =
      (∑ j, completedSpatial (π (a j)) (ρ (b j)))^(2^n) := by
  simp only [squareFactors_spatial, sum_squareFactors]

end Representations
end SynchronousBinary.GrowthAnalysis
