import SynchronousBinary.Matrix.Estimates.HilbertMatrixDefinitions
import Mathlib.Tactic

/-! The exact block-coordinate star algebra equivalence for bounded operators
on a finite Hilbert direct sum. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.HilbertMatrix
open scoped InnerProduct BigOperators
variable {I H : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp] lemma injection_apply (j : I) (u : H) (i : I) :
    injection j u i=if j=i then u else 0 := by
  simp [injection,ContinuousLinearMap.single_apply,Pi.single_apply,eq_comm]

@[simp] lemma entry_apply (T : Space I H →L[ℂ] Space I H) (i j : I) (u : H) :
    entry T i j u=T (injection j u) i := rfl

@[simp] lemma ofMatrix_apply (X : Matrix I I (H →L[ℂ] H)) (x : Space I H) (i : I) :
    ofMatrix X x i=∑ j, X i j (x j) := by
  simp [ofMatrix,coordinate]

lemma sum_injection (x : Space I H) : (∑ j, injection j (x j))=x := by
  ext i
  simp [WithLp.ofLp_sum,Finset.sum_apply,injection_apply]

lemma entry_ofMatrix (X : Matrix I I (H →L[ℂ] H)) :
    entry (ofMatrix X)=X := by
  funext i j
  ext u
  simp [entry_apply,ofMatrix_apply,injection_apply,apply_ite]

lemma ofMatrix_entry (T : Space I H →L[ℂ] Space I H) : ofMatrix (entry T)=T := by
  ext x i
  rw [ofMatrix_apply]
  simp only [entry_apply]
  have h := congrArg (fun y : Space I H => y i) (map_sum T (fun j => injection j (x j)) Finset.univ)
  rw [sum_injection] at h
  simpa only [WithLp.ofLp_sum,Finset.sum_apply] using h.symm

lemma entry_injective : Function.Injective (entry :
    (Space I H →L[ℂ] Space I H) → Matrix I I (H →L[ℂ] H)) := by
  intro S T h
  rw [←ofMatrix_entry S,←ofMatrix_entry T,h]

lemma ofMatrix_mul (X Y : Matrix I I (H →L[ℂ] H)) :
    ofMatrix (X*Y)=ofMatrix X*ofMatrix Y := by
  ext x i
  simp only [ofMatrix_apply,Matrix.mul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply,map_sum]
  rw [Finset.sum_comm]

lemma ofMatrix_add (X Y : Matrix I I (H →L[ℂ] H)) :
    ofMatrix (X+Y)=ofMatrix X+ofMatrix Y := by
  ext x i
  simp [ofMatrix_apply,Finset.sum_add_distrib]

lemma ofMatrix_smul (c : ℂ) (X : Matrix I I (H →L[ℂ] H)) :
    ofMatrix (c • X)=c • ofMatrix X := by
  ext x i
  simp [ofMatrix_apply,Finset.smul_sum]

variable [CompleteSpace H]

lemma injection_adjoint (i : I) : (injection i : H →L[ℂ] Space I H).adjoint=coordinate i := by
  ext x
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply,injection_apply]
  rw [Finset.sum_eq_single i]
  · simp [coordinate]
  · intro j _ hji
    simp [hji.symm]
  · simp

lemma coordinate_adjoint (i : I) : (coordinate i : Space I H →L[ℂ] H).adjoint=injection i := by
  rw [←injection_adjoint,ContinuousLinearMap.adjoint_adjoint]

lemma entry_star (T : Space I H →L[ℂ] Space I H) (i j : I) :
    entry (star T) i j=star (entry T j i) := by
  change (coordinate i).comp ((ContinuousLinearMap.adjoint T).comp (injection j))=
    ContinuousLinearMap.adjoint ((coordinate j).comp (T.comp (injection i)))
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    injection_adjoint,coordinate_adjoint,ContinuousLinearMap.comp_assoc]

lemma ofMatrix_star (X : Matrix I I (H →L[ℂ] H)) : ofMatrix (star X)=star (ofMatrix X) := by
  apply entry_injective
  funext i j
  rw [entry_ofMatrix,entry_star,entry_ofMatrix]
  rfl

def equivalence : Matrix I I (H →L[ℂ] H) ≃⋆ₐ[ℂ] (Space I H →L[ℂ] Space I H) where
  toFun := ofMatrix
  invFun := entry
  left_inv := entry_ofMatrix
  right_inv := ofMatrix_entry
  map_mul' := ofMatrix_mul
  map_add' := ofMatrix_add
  map_smul' := ofMatrix_smul
  map_star' := ofMatrix_star

end SynchronousBinary.HilbertMatrix
