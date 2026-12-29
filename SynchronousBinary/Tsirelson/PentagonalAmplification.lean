import SynchronousBinary.Tsirelson.PentagonalPolar
import SynchronousBinary.Tsirelson.DualTrace

/-! Amplification of a physical traced form in the reordered eigenbasis. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.AppendixB

abbrev EntryForm := (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → ℝ

variable {B : Type*} [Ring B] [Algebra ℂ B]

def amplified (F : EntryForm) (σ : B →ₗ[ℂ] ℂ) (X : Matrix (Fin 5) (Fin 5) B) : ℝ :=
  (∑ i, ∑ j, F i j * (σ (X i.1 i.2 * X j.1 j.2)).re) / 5

theorem amplified_diagonal (F : EntryForm) (σ : B →ₗ[ℂ] ℂ) (X : Fin 5 → B) :
    5 * amplified F σ (Matrix.diagonal X) =
      Dual.trScore σ (fun i j => F (i,i) (j,j)) X := by
  unfold amplified Dual.trScore
  rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
  simp [Fintype.sum_prod_type,Matrix.diagonal_apply,ite_mul,apply_ite]

theorem amplified_polar (u : Inputs) (F : EntryForm)
    (hF : ∀ i j, F (i,i) (j,j) = polar u i j) (σ : B →ₗ[ℂ] ℂ) (X : Fin 5 → B) :
    5 * amplified F σ (Matrix.diagonal X) = Dual.trScore σ (polar u) X := by
  rw [amplified_diagonal]
  simp only [hF]

end SynchronousBinary.Tsirelson.AppendixB
