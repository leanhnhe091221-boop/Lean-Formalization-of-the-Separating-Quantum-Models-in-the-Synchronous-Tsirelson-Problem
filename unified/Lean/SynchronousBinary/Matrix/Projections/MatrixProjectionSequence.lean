import SynchronousBinary.Matrix.Analysis.MatrixTracialAlgebra

/-! Actual projection sequences are uniformly operator bounded and remain
projections after passing to the matrix 2-norm quotient. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} (dims : ι → ℕ)

def boundedProjectionSequence (P : (i : ι) → CMatrix (dims i))
    (hP : ∀ i, IsStarProjection (P i)) : BoundedMatrixSequence dims :=
  ⟨P,1,zero_le_one,fun i => IsStarProjection.norm_le (P i) (hP i)⟩

theorem boundedProjectionSequence_isProjection (P : (i : ι) → CMatrix (dims i))
    (hP : ∀ i, IsStarProjection (P i)) :
    IsStarProjection (boundedProjectionSequence dims P hP) := by
  constructor
  · apply Subtype.ext
    exact funext fun i => (hP i).isIdempotentElem.eq
  · apply Subtype.ext
    exact funext fun i => (hP i).isSelfAdjoint.star_eq

end SynchronousBinary.MatrixAnalysis
