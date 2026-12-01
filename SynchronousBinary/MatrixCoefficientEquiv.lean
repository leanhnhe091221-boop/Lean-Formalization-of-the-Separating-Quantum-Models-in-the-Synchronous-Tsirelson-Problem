import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic

/-! Transporting matrix coefficients along a complex star algebra equivalence. -/
noncomputable section
namespace SynchronousBinary.MatrixFrame
variable {A B I : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable [Ring B] [StarRing B] [Algebra ℂ B] [Fintype I] [DecidableEq I]

def mapCoefficients (Ψ : A ≃⋆ₐ[ℂ] B) : Matrix I I A ≃⋆ₐ[ℂ] Matrix I I B :=
  StarAlgEquiv.ofAlgEquiv Ψ.toAlgEquiv.mapMatrix (by
    intro a
    ext i j
    exact map_star Ψ (a j i))

@[simp] lemma mapCoefficients_apply (Ψ : A ≃⋆ₐ[ℂ] B) (a : Matrix I I A) (i j : I) :
    mapCoefficients Ψ a i j=Ψ (a i j) := rfl

lemma mapCoefficients_diagonal (Ψ : A ≃⋆ₐ[ℂ] B) (c : I → A) :
    mapCoefficients Ψ (Matrix.diagonal c)=Matrix.diagonal (fun i => Ψ (c i)) := by
  ext i j
  by_cases hij : i=j
  · subst j; simp only [mapCoefficients_apply,Matrix.diagonal_apply_eq]
  · simp only [mapCoefficients_apply,Matrix.diagonal_apply_ne _ hij,map_zero]

lemma mapCoefficients_scalar_blocks (Ψ : A ≃⋆ₐ[ℂ] B) (c : I → ℂ) :
    mapCoefficients Ψ (Matrix.diagonal (Sum.elim (fun i => c i • (1:A)) (fun _ : I => 0)))=
      Matrix.diagonal (Sum.elim (fun i => c i • (1:B)) (fun _ : I => 0)) := by
  rw [mapCoefficients_diagonal]
  congr 1
  funext i
  cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,map_smul,map_one,map_zero]

lemma mapCoefficients_digit_blocks (Ψ : A ≃⋆ₐ[ℂ] B) (e : I → Bool) :
    mapCoefficients Ψ (Matrix.diagonal (Sum.elim (fun i => if e i then (1:A) else 0) (fun _ : I => 0)))=
      Matrix.diagonal (Sum.elim (fun i => if e i then (1:B) else 0) (fun _ : I => 0)) := by
  rw [mapCoefficients_diagonal]
  congr 1
  funext i
  cases i with
  | inl i => cases he : e i <;> simp [he]
  | inr i => simp only [Sum.elim_inr,map_zero]

lemma mapCoefficients_scalar_matrix (Ψ : A ≃⋆ₐ[ℂ] B) (c : Matrix I I ℂ) :
    mapCoefficients Ψ (fun i j => c i j • (1:A))=(fun i j => c i j • (1:B)) := by
  ext i j
  change Ψ (c i j • (1:A))=c i j • (1:B)
  rw [map_smul,map_one]

end SynchronousBinary.MatrixFrame
