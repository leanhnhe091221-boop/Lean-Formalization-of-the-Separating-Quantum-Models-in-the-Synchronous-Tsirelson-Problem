import SynchronousBinary.Matrix.Projections.MatrixProjectionSequence
import SynchronousBinary.Shared.Analysis.PositiveMatrixRounding

/-! Every projection in the actual matrix 2-norm quotient lifts to matrix
projections. Squaring an arbitrary lift gives a positive lift; spectral rounding
then changes it by a 2-null sequence. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*} (dims : ι → ℕ) (L : Filter ι)

theorem matrixQuotient_projection_lift (x : MatrixTracialQuotient dims L)
    (hx : IsStarProjection x) :
    ∃ P : BoundedMatrixSequence dims, (∀ i, IsStarProjection (P.val i)) ∧
      matrixQuotientMk dims L P=x := by
  obtain ⟨A,hA⟩ := matrixQuotientMk_surjective dims L x
  let B := star A*A
  have hB : matrixQuotientMk dims L B=x := by
    change matrixQuotientMk dims L (star A*A)=x
    rw [map_mul,← matrixQuotientMk_star,hA,hx.isSelfAdjoint.star_eq,hx.isIdempotentElem.eq]
  let P := boundedProjectionSequence dims (fun i => matrixHalfProjection (B.val i))
    (fun i => matrixHalfProjection_isStarProjection _)
  refine ⟨P,fun i => matrixHalfProjection_isStarProjection _,?_⟩
  have hdefect : matrixQuotientMk dims L (B*B-B)=0 := by
    rw [map_sub,map_mul,hB,hx.isIdempotentElem.eq,sub_self]
  have ht := ((matrixQuotientMk_eq_zero_iff dims L _).mp hdefect).const_mul 2
  rw [mul_zero] at ht
  have herr : Tendsto (fun i => hsNorm (P.val i-B.val i)) L (𝓝 0) := by
    apply squeeze_zero (fun i => hsNorm_nonneg _) _ ht
    intro i
    exact positive_matrix_projection_rounding (dims i) (star_mul_self_nonneg (A.val i))
  exact ((matrixQuotientMk_eq_iff dims L P B).mpr herr).trans hB

end SynchronousBinary.MatrixAnalysis
