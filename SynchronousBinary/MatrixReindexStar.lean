import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic

/-! Matrix reindexing as a complex star algebra equivalence, preserving the
sum of a functional on diagonal entries. -/
noncomputable section
namespace SynchronousBinary.MatrixFrame
variable {A I J : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def reindexStar (β : I ≃ J) : Matrix I I A ≃⋆ₐ[ℂ] Matrix J J A :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ A β) (fun _ => rfl)

@[simp] lemma reindexStar_apply (β : I ≃ J) (a : Matrix I I A) (i j : J) :
    reindexStar β a i j=a (β.symm i) (β.symm j) := rfl

lemma reindexStar_scalar_matrix (β : I ≃ J) (c : Matrix I I ℂ) :
    reindexStar β (fun i j => c i j • (1:A))=
      (fun i j => c (β.symm i) (β.symm j) • (1:A)) := rfl

lemma reindexStar_diagonal_sum (β : I ≃ J) (ρ : A → ℂ) (a : Matrix I I A) :
    (∑ i, ρ (reindexStar β a i i))=∑ i, ρ (a i i) := by
  simp only [reindexStar_apply]
  exact β.symm.sum_comp (fun i => ρ (a i i))

end SynchronousBinary.MatrixFrame
