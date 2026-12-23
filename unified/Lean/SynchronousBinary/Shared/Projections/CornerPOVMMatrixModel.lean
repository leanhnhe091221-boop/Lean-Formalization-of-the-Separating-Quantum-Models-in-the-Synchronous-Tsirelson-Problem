import SynchronousBinary.Shared.Projections.ProjectionCornerMatrices
import SynchronousBinary.Shared.Projections.POVMMomentBounds

/-! A nonzero finite matrix corner carries an actual smaller matrix POVM,
with the normalized corner trace. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem corner_povm_moments_realizable {d : ℕ} {I : Type*} [Fintype I]
    (E : CMatrix d) (hE : IsStarProjection E) (hne : E≠0)
    (A : I → CMatrix d) (hA : ∀ i, 0≤A i)
    (hs : ∑ i, A i=E) (hEA : ∀ i, E*A i*E=A i) :
    MatrixPOVMRealizable (fun i j => (A i*A j).trace.re/E.trace.re) := by
  classical
  obtain ⟨r,hr,G,hGi,hGf,htr⟩ := exists_projection_frame hE hne
  have hAE (i : I) : A i*E=A i := by
    calc
      A i*E=(E*A i*E)*E := congrArg (fun X => X*E) (hEA i).symm
      _ = E*A i*E := by rw [mul_assoc (E*A i),hE.isIdempotentElem.eq]
      _ = A i := hEA i
  let Q (i : I) := Gᴴ*A i*G
  refine ⟨r,hr,Q,?_,?_,?_⟩
  · intro i
    exact Matrix.nonneg_iff_posSemidef.mpr ((hA i).posSemidef.conjTranspose_mul_mul_same G)
  · change (∑ i, Gᴴ*A i*G)=1
    rw [← Matrix.sum_mul,← Matrix.mul_sum,hs,← hGf]
    calc
      Gᴴ*(G*Gᴴ)*G = (Gᴴ*G)*(Gᴴ*G) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hGi,mul_one]
  · funext i j
    have ht : (Q i*Q j).trace=(A i*A j).trace := by
      dsimp only [Q]
      rw [frame_compression_product G hGf (A i) (A j) (hAE i)]
      exact frame_compression_trace G hGf (A i*A j) (by rw [mul_assoc,hAE j])
    simp only [matrixMoments,ht,htr,Complex.natCast_re]

end SynchronousBinary.MatrixAnalysis
