import SynchronousBinary.Matrix.Estimates.HilbertMatrixCoordinates

/-! Block entries of algebra operations and the diagonal amplification of a
single operator. These identities will establish double-commutant closure. -/
noncomputable section
namespace SynchronousBinary.HilbertMatrix
open scoped BigOperators
variable {I H : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma entry_mul (S T : Space I H →L[ℂ] Space I H) (i j : I) :
    entry (S*T) i j=∑ k, entry S i k*entry T k j := by
  change ((equivalence (I := I) (H := H)).symm (S*T)) i j=_
  rw [map_mul,Matrix.mul_apply]
  rfl

lemma entry_add (S T : Space I H →L[ℂ] Space I H) (i j : I) :
    entry (S+T) i j=entry S i j+entry T i j := by
  change ((equivalence (I := I) (H := H)).symm (S+T)) i j=_
  rw [map_add]
  rfl

lemma entry_smul (c : ℂ) (T : Space I H →L[ℂ] Space I H) (i j : I) :
    entry (c • T) i j=c • entry T i j := by
  change ((equivalence (I := I) (H := H)).symm (c • T)) i j=_
  rw [map_smul]
  rfl

lemma entry_zero (i j : I) : entry (0 : Space I H →L[ℂ] Space I H) i j=0 := by
  change ((equivalence (I := I) (H := H)).symm 0) i j=0
  rw [map_zero]
  rfl

lemma entry_one (i j : I) : entry (1 : Space I H →L[ℂ] Space I H) i j=if i=j then 1 else 0 := by
  change ((equivalence (I := I) (H := H)).symm 1) i j=_
  rw [map_one]
  exact Matrix.one_apply

def diagonal (b : H →L[ℂ] H) : Space I H →L[ℂ] Space I H :=
  ofMatrix (Matrix.diagonal (fun _ : I => b))

lemma entry_diagonal_mul (b : H →L[ℂ] H) (T : Space I H →L[ℂ] Space I H) (i j : I) :
    entry (diagonal b*T) i j=b*entry T i j := by
  rw [entry_mul]
  simp [diagonal,entry_ofMatrix,Matrix.diagonal_apply,ite_mul]

lemma entry_mul_diagonal (b : H →L[ℂ] H) (T : Space I H →L[ℂ] Space I H) (i j : I) :
    entry (T*diagonal b) i j=entry T i j*b := by
  rw [entry_mul]
  simp [diagonal,entry_ofMatrix,Matrix.diagonal_apply,mul_ite]

end SynchronousBinary.HilbertMatrix
