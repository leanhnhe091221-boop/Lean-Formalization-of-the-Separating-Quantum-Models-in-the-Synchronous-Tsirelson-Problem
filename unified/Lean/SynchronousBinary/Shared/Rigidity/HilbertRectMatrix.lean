import SynchronousBinary.Matrix.Estimates.HilbertMatrixCoordinates

/-! Rectangular block matrices between finite Hilbert direct sums. -/
noncomputable section
namespace SynchronousBinary.HilbertMatrix
open Matrix
open scoped BigOperators
variable {I J K H : Type*} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ofRectMatrix (X : Matrix I J (H →L[ℂ] H)) : Space J H →L[ℂ] Space I H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ∑ j, (X i j).comp (coordinate j)))

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
@[simp] lemma ofRectMatrix_apply (X : Matrix I J (H →L[ℂ] H)) (x : Space J H) (i : I) :
    ofRectMatrix X x i=∑ j, X i j (x j) := by
  simp [ofRectMatrix,coordinate]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma ofRectMatrix_mul (X : Matrix I J (H →L[ℂ] H)) (Y : Matrix J K (H →L[ℂ] H)) :
    ofRectMatrix (X*Y)=(ofRectMatrix X).comp (ofRectMatrix Y) := by
  ext x i
  simp only [ofRectMatrix_apply,Matrix.mul_apply,_root_.sum_apply,
    mul_apply_eq_comp,ContinuousLinearMap.comp_apply,map_sum]
  rw [Finset.sum_comm]

omit [DecidableEq I] in
lemma ofRectMatrix_square (X : Matrix I I (H →L[ℂ] H)) : ofRectMatrix X=ofMatrix X := rfl

omit [Fintype I] [DecidableEq I] in
lemma coordinate_rect_injection (X : Matrix I J (H →L[ℂ] H)) (i : I) (j : J) :
    (coordinate i).comp ((ofRectMatrix X).comp (injection j))=X i j := by
  ext u
  change (ofRectMatrix X) (injection j u) i=X i j u
  simp [ofRectMatrix_apply,injection_apply,apply_ite]

omit [Fintype I] [DecidableEq I] in
lemma rect_ext {S T : Space J H →L[ℂ] Space I H}
    (h : ∀ i j, (coordinate i).comp (S.comp (injection j))=
      (coordinate i).comp (T.comp (injection j))) : S=T := by
  ext x i
  rw [←sum_injection x,map_sum,map_sum]
  simp only [WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun R : H →L[ℂ] H => R (x j)) (h i j)

variable [CompleteSpace H]

lemma ofRectMatrix_adjoint (X : Matrix I J (H →L[ℂ] H)) :
    ofRectMatrix Xᴴ=(ofRectMatrix X).adjoint := by
  apply rect_ext
  intro j i
  rw [coordinate_rect_injection]
  have h := congrArg ContinuousLinearMap.adjoint (coordinate_rect_injection X i j)
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    injection_adjoint,coordinate_adjoint,ContinuousLinearMap.comp_assoc] at h
  exact h.symm

end SynchronousBinary.HilbertMatrix
