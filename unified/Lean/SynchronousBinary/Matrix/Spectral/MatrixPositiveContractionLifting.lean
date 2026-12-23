import SynchronousBinary.Shared.Analysis.CStarPositiveClamp
import SynchronousBinary.Matrix.Ultraproducts.MatrixQuotientWOTIdentification

/-! Positive contractions in the concrete matrix ultraproduct have genuine
coordinate positive-contraction representatives in the same matrix sizes. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def matrixOperatorProductEval {ι : Type*} (dims : ι → ℕ) (hd : ∀ i, 0 < dims i) (i : ι) :
    MatrixOperatorProduct dims hd →⋆ₐ[ℂ] CMatrix (dims i) where
  toFun a := a i
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem matrixFinite_positive_contraction_lift (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (T : MatrixFiniteOperatorAlgebra dims hd U) (hT : 0≤T) (hT1 : T≤1) :
    ∃ B : BoundedMatrixSequence dims, (∀ n, 0≤B.val n ∧ B.val n≤1) ∧
      matrixFiniteEmbedding dims hd U (matrixQuotientMk dims (U : Filter ℕ) B)=T := by
  obtain ⟨x,hx⟩ := matrixFiniteEmbedding_surjective dims hd U hU T
  obtain ⟨A,hA⟩ := matrixQuotientMk_surjective dims (U : Filter ℕ) x
  let a := (matrixOperatorProductEquiv dims hd).symm A
  let φ := matrixProductToFinite dims hd U
  have ha : φ a=T := by
    rw [matrixProductToFinite_apply,(matrixOperatorProductEquiv dims hd).apply_symm_apply,hA,hx]
  let b := cstarPositiveClamp (realPart a : MatrixOperatorProduct dims hd)
  let B := matrixOperatorProductEquiv dims hd b
  refine ⟨B,?_,?_⟩
  · intro n
    let : NeZero (dims n) := ⟨Nat.ne_of_gt (hd n)⟩
    have he : B.val n=cstarPositiveClamp (matrixOperatorProductEval dims hd n (realPart a)) :=
      map_cstarPositiveClamp (matrixOperatorProductEval dims hd n) (realPart a) (realPart a).property
    have hp : 0≤B.val n := by rw [he]; exact cstarPositiveClamp_nonneg _
    refine ⟨hp,(CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp ?_⟩
    exact (matrixOperatorProduct_apply_norm_le dims hd b n).trans (cstarPositiveClamp_norm_le _)
  · change φ (cstarPositiveClamp (realPart a : MatrixOperatorProduct dims hd))=T
    rw [map_cstarPositiveClamp φ _ (realPart a).property,map_realPart,ha,hT.isSelfAdjoint.coe_realPart,
      cstarPositiveClamp_eq_self T hT hT1]

end SynchronousBinary.MatrixAnalysis
