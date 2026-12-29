import SynchronousBinary.Tsirelson.WeightedOdd

/-! The five-cycle comparison localized at all finite matrix
amplifications of a single tracial algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson

variable {A : Type*} [Ring A] [Algebra ℂ A]

def LocalCycle.tr (τ : A →ₗ[ℂ] ℂ) (I : Type) [Fintype I] :
    Matrix I I A →ₗ[ℂ] ℂ where
  toFun X := (∑ i, τ (X i i)) / (Fintype.card I : ℂ)
  map_add' X Y := by simp [Finset.sum_add_distrib,add_div]
  map_smul' c X := by simp; rw [← Finset.mul_sum,mul_div_assoc]

theorem LocalCycle.tr_apply (τ : A →ₗ[ℂ] ℂ) (I : Type) [Fintype I] (X : Matrix I I A) :
    LocalCycle.tr τ I X = (∑ i, τ (X i i)) / (Fintype.card I : ℂ) := rfl

def LocalC [StarRing A] (τ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → Weighted.Transfers (LocalCycle.tr τ (Fin k)) (fun _ : Fin 5 => 1)

end SynchronousBinary.Tsirelson
