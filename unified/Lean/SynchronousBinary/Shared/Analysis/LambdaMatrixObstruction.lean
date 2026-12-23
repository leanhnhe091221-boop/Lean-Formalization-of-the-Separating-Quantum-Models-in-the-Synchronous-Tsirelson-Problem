import SynchronousBinary.Shared.Rigidity.CompressorMatrixNormalization
import SynchronousBinary.Reference.Groups.ReferenceGroupsLaurentSeparation
import SynchronousBinary.Reference.Groups.ReferenceGroupsLambdaHNN

/-! The specified Lambda central element is nontrivial but vanishes in every matrix tracial quotient. -/

namespace SynchronousBinary.Construction

open MatrixAnalysis Filter

theorem lambda_J_nontrivial : Lambda.JElement ≠ 1 :=
  Lambda.JElement_ne_one_of_strict_compression Compressor.backwardConjugate_not_mem_positiveSubgroup

theorem lambda_matrix_nonembedding (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (L : Ultrafilter ℕ) (hL : (L : Filter ℕ) ≤ atTop)
    (φ : Lambda.GroupLambda →* unitary (MatrixTracialQuotient dims (L : Filter ℕ))) :
    Lambda.JElement ≠ 1 ∧ ¬Function.Injective φ := by
  refine ⟨lambda_J_nontrivial, ?_⟩
  intro hinj
  exact lambda_J_nontrivial (hinj ((lambda_matrix_J_eq_one dims hd L hL φ).trans (map_one φ).symm))

end SynchronousBinary.Construction
