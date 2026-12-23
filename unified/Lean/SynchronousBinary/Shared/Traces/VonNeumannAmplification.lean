import SynchronousBinary.Matrix.Estimates.HilbertMatrixAlgebra
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder

/-! Matrices over a concrete von Neumann algebra, represented on the finite
Hilbert direct sum. Double-commutant closure is proved from the entry criterion. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.HilbertMatrix
open scoped BigOperators
variable {I H : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def matrixStarSubalgebra (N : VonNeumannAlgebra H) : StarSubalgebra ℂ (Space I H →L[ℂ] Space I H) where
  carrier := {T | ∀ i j, entry T i j∈N}
  zero_mem' := by intro i j; rw [entry_zero]; exact N.zero_mem
  add_mem' := by intro S T hS hT i j; rw [entry_add]; exact N.add_mem (hS i j) (hT i j)
  mul_mem' := by
    intro S T hS hT i j
    rw [entry_mul]
    exact N.toStarSubalgebra.sum_mem (fun k _ => N.mul_mem (hS i k) (hT k j))
  algebraMap_mem' := by
    intro c i j
    rw [Algebra.algebraMap_eq_smul_one,entry_smul,entry_one]
    split_ifs
    · exact N.smul_mem N.one_mem c
    · rw [smul_zero]; exact N.zero_mem
  star_mem' := by intro T hT i j; rw [entry_star]; exact star_mem (hT j i)

theorem matrix_double_commutant (N : VonNeumannAlgebra H) :
    Set.centralizer (Set.centralizer (matrixStarSubalgebra (I := I) N : Set (Space I H →L[ℂ] Space I H)))=
      (matrixStarSubalgebra (I := I) N : Set (Space I H →L[ℂ] Space I H)) := by
  apply Set.Subset.antisymm _ Set.subset_centralizer_centralizer
  intro T hT i j
  change entry T i j∈(N : Set (H →L[ℂ] H))
  rw [←N.centralizer_centralizer]
  intro b hb
  have hd : diagonal (I := I) b∈Set.centralizer (matrixStarSubalgebra (I := I) N : Set (Space I H →L[ℂ] Space I H)) := by
    intro S hS
    apply entry_injective
    funext i j
    rw [entry_mul_diagonal,entry_diagonal_mul]
    exact hb _ (hS i j)
  have hc := congrArg (fun R => entry R i j) (hT (diagonal b) hd)
  rw [entry_diagonal_mul,entry_mul_diagonal] at hc
  exact hc

def amplification (N : VonNeumannAlgebra H) : VonNeumannAlgebra (Space I H) where
  toStarSubalgebra := matrixStarSubalgebra N
  centralizer_centralizer' := matrix_double_commutant N

def representedMatrices (N : VonNeumannAlgebra H) :
    Matrix I I N.toStarSubalgebra →⋆ₐ[ℂ] (Space I H →L[ℂ] Space I H) :=
  equivalence.toStarAlgHom.comp
    { N.toStarSubalgebra.subtype.toAlgHom.mapMatrix with
      map_star' := by
        intro X
        apply Matrix.ext
        intro i j
        exact map_star N.toStarSubalgebra.subtype (X j i) }

lemma representedMatrices_entry (N : VonNeumannAlgebra H) (X : Matrix I I N.toStarSubalgebra)
    (i j : I) : entry (representedMatrices N X) i j=(X i j:H →L[ℂ] H) := by
  change entry (ofMatrix (fun i j => (X i j:H →L[ℂ] H))) i j=_
  rw [entry_ofMatrix]

def amplificationEquiv (N : VonNeumannAlgebra H) :
    Matrix I I N.toStarSubalgebra ≃⋆ₐ[ℂ] (amplification (I := I) N).toStarSubalgebra where
  toFun X := ⟨representedMatrices N X,by
    intro i j
    rw [representedMatrices_entry]
    exact (X i j).property⟩
  invFun T i j := ⟨entry T.val i j,T.property i j⟩
  left_inv X := by
    funext i j
    apply Subtype.ext
    exact representedMatrices_entry N X i j
  right_inv T := by
    apply Subtype.ext
    change ofMatrix (entry T.val)=T.val
    exact ofMatrix_entry T.val
  map_mul' X Y := Subtype.ext ((representedMatrices N).map_mul X Y)
  map_add' X Y := Subtype.ext ((representedMatrices N).map_add X Y)
  map_smul' c X := Subtype.ext (map_smul (representedMatrices N) c X)
  map_star' X := Subtype.ext (map_star (representedMatrices N) X)

theorem exists_matrix_amplification (N : VonNeumannAlgebra H) :
    ∃ (M : VonNeumannAlgebra (Space I H))
      (Φ : Matrix I I N.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      ∀ X i j, entry (Φ X).val i j=(X i j:H →L[ℂ] H) := by
  exact ⟨amplification N,amplificationEquiv N,representedMatrices_entry N⟩

end SynchronousBinary.HilbertMatrix
