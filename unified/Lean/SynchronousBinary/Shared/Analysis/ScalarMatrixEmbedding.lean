import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic

/-! The canonical scalar matrix embedding, entry by entry tensoring with one. -/
noncomputable section
namespace SynchronousBinary.MatrixSpectral
variable {I A : Type*} [Fintype I] [DecidableEq I]
variable [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

def scalarEmbedding : Matrix I I ℂ →⋆ₐ[ℂ] Matrix I I A :=
  { (Algebra.ofId ℂ A).mapMatrix with
    map_star' := by
      intro X
      ext i j
      exact map_star (StarAlgHom.ofId ℂ A) (X j i) }

@[simp] lemma scalarEmbedding_apply (X : Matrix I I ℂ) (i j : I) :
    scalarEmbedding (A := A) X i j=X i j • (1:A) :=
  Algebra.algebraMap_eq_smul_one (X i j)

end SynchronousBinary.MatrixSpectral
