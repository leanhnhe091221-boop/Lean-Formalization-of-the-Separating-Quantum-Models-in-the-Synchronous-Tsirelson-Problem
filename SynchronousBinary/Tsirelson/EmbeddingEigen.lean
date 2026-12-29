import SynchronousBinary.Tsirelson.EmbeddingCoordinates
import SynchronousBinary.Tsirelson.ResponseLiftPair
import SynchronousBinary.Tsirelson.ResponseSpectral

/-! §§12.2–3. Rotate amplified coordinates to the eigenbasis of
the moving physical anchor. Reading the diagonal of a rotated velocity
is exactly pairing its original matrix with the rank-one probe. -/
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


open Band (Family OrthoRows Eig)
open Phys (eigVec)
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem tensor_id : tensor (1 : Band.Mat d) (1:A) = 1 := by
  ext i j
  simp [Matrix.one_apply,ite_smul]

def rotateUnits (A : Type*) [CStarAlgebra A] (v : Family d) (hv : OrthoRows v) :
    unitary (Mat A d) := by
  refine ⟨tensor (Matrix.of v) 1,?_,?_⟩
  · rw [tensor_star,tensor_mul,star_one,one_mul]
    have h : (Matrix.of v).transpose * Matrix.of v = 1 := by
      ext i j
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]
        using hv.cols i j
    rw [h,tensor_id]
  · rw [tensor_star,tensor_mul,star_one,one_mul]
    have h : Matrix.of v * (Matrix.of v).transpose = 1 := by
      ext i j
      simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.one_apply]
        using hv i j
    rw [h,tensor_id]

def rotateCoordinates (A : Type*) [CStarAlgebra A] (v : Family d) (hv : OrthoRows v) :
    Mat A d ≃⋆ₐ[ℂ] Mat A d := Unitary.conjStarAlgAut ℂ (Mat A d) (rotateUnits A v hv)

theorem rotateCoordinates_apply (v : Family d) (hv : OrthoRows v) (X : Mat A d) :
    rotateCoordinates A v hv X =
      tensor (Matrix.of v) 1 * X * tensor (Matrix.of v).transpose 1 := by
  change tensor (Matrix.of v) 1 * X * star (tensor (Matrix.of v) (1:A)) = _
  rw [tensor_star,star_one]

theorem rotateCoordinates_diag (v : Family d) (hv : OrthoRows v) (X : Mat A d) (i : Fin d) :
    rotateCoordinates A v hv X i i = read (probe (eigVec v hv) i) X := by
  rw [rotateCoordinates_apply,probe,Phys.eigVec_val,sub_add_cancel]
  simp only [read,Matrix.mul_apply,Matrix.transpose_apply,tensor_apply,Matrix.of_apply,
    Matrix.vecMulVec_apply,Finset.smul_sum,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_smul]

theorem rotateCoordinates_anchor (v : Family d) (hv : OrthoRows v) (M : Band.Mat d)
    (s : Fin d → ℝ) (he : ∀ i, Eig M (s i) (v i)) :
    rotateCoordinates A v hv (tensor M 1) = Matrix.diagonal (fun i => s i • (1:A)) := by
  have h : (Matrix.of v) * (M * (Matrix.of v).transpose) = Matrix.diagonal s := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_apply]
    have hcol (k : Fin d) : (M * (Matrix.of v).transpose) k j = s j * v j k := by
      rw [Matrix.mul_apply]
      exact he j k
    simp only [hcol,Matrix.of_apply,mul_left_comm _ (s j),← Finset.mul_sum,hv i j]
    by_cases hij : i = j <;> simp [hij]
  rw [rotateCoordinates_apply,Matrix.mul_assoc,tensor_mul,tensor_mul,h,mul_one,mul_one]
  ext i j
  simp [Matrix.diagonal_apply,ite_smul]

theorem rotateCoordinates_sum (v : Family d) (hv : OrthoRows v) (X : Mat A d) :
    (∑ i, rotateCoordinates A v hv X i i) = ∑ i, X i i := by
  simp only [rotateCoordinates_diag v hv,read,probe,Phys.eigVec_val,sub_add_cancel,
    Matrix.vecMulVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [←Finset.sum_smul,show ∀ k, (∑ i, v i j * v i k) = _ from hv.cols j]
  simp [ite_smul]

variable [PartialOrder A] [PartialOrder B]
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ)
    (q p : B ≃⋆ₐ[ℂ] Mat A d)
    (v : Family d) (hv : OrthoRows v)

theorem rotateCoordinates_trace :
    (∀ Y, (d:ℝ) * (τ Y).re = ∑ i, (θ (q Y i i)).re) ↔
      ∀ Y, (d:ℝ) * (τ Y).re = ∑ i, (θ (rotateCoordinates A v hv (q Y) i i)).re := by
  simp only [← Complex.re_sum,← map_sum,rotateCoordinates_sum]

end SynchronousBinary.Tsirelson.Response.Lift
