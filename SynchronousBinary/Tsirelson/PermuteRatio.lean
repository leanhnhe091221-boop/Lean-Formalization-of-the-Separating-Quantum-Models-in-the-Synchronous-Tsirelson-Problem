import SynchronousBinary.Tsirelson.RigidChain
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Algebra.Rat

/-! Transformation rules of the diagonal and mixed coefficients
which enter the two ratios of Proposition 9.2. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
variable {ι : Type*}

def DiagonalOrbit (r : ι → ℝ) (o : ι) (m : ι → ℝ) : Prop :=
  ∀ π : Equiv.Perm ι, π o = o → ∃ L : Subfield ℝ, ∃ s a : ι → L,
    (∀ i, (s i : ℝ) = r i) ∧ (∀ i, (a i : ℝ) = m i) ∧
    ∃ σ : L ≃ₐ[ℚ] L, (∀ i, σ (s i) = s (π i)) ∧ ∀ i, σ (a i) = a (π i)

def RatioScale (r m : ι → ℝ) (b : ι → ι → ℝ) : Prop :=
  ∀ t : ℚ, t ≠ 0 → ∃ L : Subfield ℝ, ∃ s a : ι → L, ∃ B : ι → ι → L,
    (∀ i, (s i : ℝ) = r i) ∧ (∀ i, (a i : ℝ) = m i) ∧
    (∀ i j, (B i j : ℝ) = b i j) ∧
    ∃ σ : L ≃ₐ[ℚ] L, (∀ i, σ (s i) = (t : L)*s i) ∧
      (∀ i, σ (a i) = (t : L)*a i) ∧ ∀ i j, σ (B i j) = (t : L)*B i j

def BaseOrbit {n : ℕ} (r : Rigid.Site n → ℝ) (x : Fin 8 → ℝ) (q : Rigid.Weights n) : Prop :=
  ∀ π : Equiv.Perm (Rigid.Site n), ∃ L : Subfield ℝ, ∃ s : Rigid.Site n → L,
    (∀ i, (s i : ℝ) = r i) ∧ ∃ σ : L ≃ₐ[ℚ] L, (∀ i, σ (s i) = s (π i)) ∧
      (∀ i, ∃ y : L, (y : ℝ) = x i ∧ σ y = y) ∧
      (∀ i, ∃ y : L, (y : ℝ) = q.first.g i ∧ σ y = y) ∧
      ∀ i, ∃ y : L, (y : ℝ) = q.second.g i ∧ σ y = y

end SynchronousBinary.Tsirelson.Permute
