import SynchronousBinary.Tsirelson.EmbeddingConjugate

/-! §12.3. Matrix coordinates and trace identities on the auxiliary
algebras for the upper and lower estimates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Lift
open MatrixAnalysis Rigid.LinearRepair Restricted
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {n d k : ℕ}

def matrixCoordinates (d k : ℕ) :
    CMatrix (d*k) ≃⋆ₐ[ℂ] Mat (CMatrix k) d :=
  (matrixBlockFlatten d k).symm.trans CStarMatrix.ofMatrixStarAlgEquiv.symm

theorem matrixCoordinates_trace (hd : 0 < d) (x : CMatrix (d*k)) :
    (d:ℝ) * (matrixTrace _ x).re =
      ∑ i, (matrixTrace _ (matrixCoordinates d k x i i)).re := by
  obtain ⟨X,hX⟩ := (show Function.Surjective (matrixBlockFlatten d k) from (matrixBlockFlatten d k).surjective) x
  rw [← hX]
  simp only [matrixTrace_eq,matrixBlockFlatten_normalizedTrace,Complex.div_natCast_re,
    Complex.re_sum,mul_div_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity),
    matrixCoordinates,StarAlgEquiv.trans_apply,StarAlgEquiv.symm_apply_apply]
  rfl

theorem matrixCoordinates_diag (x : CMatrix (d*k)) (i : Fin d) :
    matrixCoordinates d k x i i = Blocks.block x i := by
  obtain ⟨X,hX⟩ := (show Function.Surjective (matrixBlockFlatten d k) from (matrixBlockFlatten d k).surjective) x
  rw [← hX]
  ext a b
  simp only [matrixCoordinates,StarAlgEquiv.trans_apply,StarAlgEquiv.symm_apply_apply,
    Blocks.block,Matrix.submatrix_apply,matrixBlockFlatten_apply]
  rfl

def ampCoordinates (X : Space.{0}) (d : ℕ) (hd : 0 < d) :
    (X.amp d hd).Alg ≃⋆ₐ[ℂ] Mat X.Alg d := (X.matrixEquiv d hd).symm

theorem ampCoordinates_trace (X : Space.{0}) (d : ℕ) (hd : 0 < d) (x : (X.amp d hd).Alg) :
    (d:ℝ) * ((X.amp d hd).tr x).re =
      ∑ i, (X.tr (ampCoordinates X d hd x i i)).re := by
  have h := X.matrix_trace d hd ((X.matrixEquiv d hd).symm x)
  rw [StarAlgEquiv.apply_symm_apply] at h
  rw [h,Complex.div_natCast_re, Complex.re_sum, mul_div_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity)]
  rfl

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

def frame (p : B ≃⋆ₐ[ℂ] Mat A d) (i j : Fin d) : B := p.symm (Matrix.single i j 1)

theorem frame_units (p : B ≃⋆ₐ[ℂ] Mat A (2*n+1)) :
    Rigid.MatrixUnits (n := n) (frame p) := by
  constructor
  · intro i j k l
    unfold frame
    rw [← map_mul]
    split_ifs with h
    · subst k
      simp [Matrix.single_mul_single_same]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h,map_zero]
  · intro i j
    unfold frame
    rw [← map_star, Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]
  · rw [show (∑ i, frame p i i) =
        p.symm (∑ i, Matrix.single i i (1:A)) from (map_sum _ _ _).symm,
      Matrix.sum_single_one,map_one]

theorem frame_amp (p : B ≃⋆ₐ[ℂ] Mat A (2*n+1)) (M : Rigid.Mat n) :
    p (ampHom (frame_units p) M) = tensor M (1:A) := by
  rw [ampHom_apply,Rigid.amplify]
  simp only [frame,map_sum,← Complex.coe_smul,map_smul,p.apply_symm_apply]
  ext i j
  simp [Matrix.sum_apply,Matrix.single,ite_and,Complex.coe_smul]

end SynchronousBinary.Tsirelson.Response.Lift
